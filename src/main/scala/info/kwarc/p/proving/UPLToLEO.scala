package info.kwarc.p.proving

import info.kwarc.p._

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import java.util.concurrent.TimeUnit
import scala.util.control.NonFatal

/**
  Usage:
  UPLToLEO <input.p> [leo-launcher] [timeout-seconds]
 */

object UPLToLEO {
  private val DefaultLeoLauncher = "leo3"
  private val DefaultTimeoutSeconds = 60
  private val ProcessGraceSeconds = 45

  private case class LeoExecution(
    command: String,
    output: String,
    exitCode: Int,
    timedOut: Boolean
  )

  def main(args: Array[String]): Unit = {
    if (args.isEmpty || args.length > 3) {
      System.err.println(
        "Usage: UPLToLEO <input.p> [leo-launcher] [timeout-seconds]\n" +
          "Alternatively set LEO3_COMMAND and LEO3_TIMEOUT_SECONDS environment variables."
      )
      sys.exit(2)
    }

    val inputPath = Paths.get(args(0)).toAbsolutePath.normalize()
    val leoLauncher = args.lift(1)
      .orElse(sys.env.get("LEO3_COMMAND"))
      .getOrElse(DefaultLeoLauncher)
    val timeoutSeconds = args.lift(2)
      .orElse(sys.env.get("LEO3_TIMEOUT_SECONDS"))
      .map(_.toInt)
      .getOrElse(DefaultTimeoutSeconds)

    if (timeoutSeconds <= 0) {
      throw new IllegalArgumentException("The LEO-III timeout must be greater than zero.")
    }

    run(inputPath, leoLauncher, timeoutSeconds)
  }

  def run(inputPath: Path, leoLauncher: String, timeoutSeconds: Int): Unit = {
    require(Files.isRegularFile(inputPath), s"UPL input file does not exist: $inputPath")
    require(timeoutSeconds > 0, "The LEO-III timeout must be greater than zero.")

    val absoluteInput = inputPath.toAbsolutePath.normalize()
    val tptpPath = siblingOutputPath(absoluteInput, "TPTP")
    val resultPath = siblingOutputPath(absoluteInput, "Result")

    println(s"[1/4] Reading UPL file: $absoluteInput")
    val source = Files.readString(absoluteInput, StandardCharsets.UTF_8)

    println("[2/4] Parsing UPL source and building the AST...")
    val origin = SourceOrigin(absoluteInput.toString)
    val ast = Parser.text(origin, source, ErrorThrower)

    println("[3/4] Translating AST to TPTP and writing the result...")
    val tptpText = TPTPTranslator(ast, BoolValue(true)).toString
    Files.writeString(tptpPath, ensureTrailingNewline(tptpText), StandardCharsets.UTF_8)
    println(s"      TPTP file written: $tptpPath")

    println("[4/4] Starting local LEO-III...")
    val execution = try {
      Some(runLeo(tptpPath, leoLauncher, timeoutSeconds))
    } catch {
      case NonFatal(error) =>
        val command = describeCommand(leoLauncher, tptpPath, timeoutSeconds)
        val failureReport =
          s"UPL input: $absoluteInput\n" +
            s"TPTP input: $tptpPath\n" +
            s"LEO-III command: $command\n\n" +
            "========== LEO-III START FAILURE ==========" +
            s"\n${error.getClass.getName}: ${Option(error.getMessage).getOrElse("No error message")}\n"
        Files.writeString(resultPath, failureReport, StandardCharsets.UTF_8)
        throw new RuntimeException(s"Could not start LEO-III. Details were saved to $resultPath", error)
    }

    val leo = execution.get
    val resultReport =
      s"UPL input: $absoluteInput\n" +
        s"TPTP input: $tptpPath\n" +
        s"LEO-III command: ${leo.command}\n" +
        s"LEO-III time limit: $timeoutSeconds seconds\n" +
        s"Process exit code: ${leo.exitCode}\n" +
        s"Process forcibly timed out: ${if (leo.timedOut) "yes" else "no"}\n\n" +
        "========== LEO-III LOG AND RESULT ==========" +
        "\n" + leo.output

    Files.writeString(resultPath, ensureTrailingNewline(resultReport), StandardCharsets.UTF_8)
    println(s"      LEO-III log/result written: $resultPath")

    if (leo.timedOut) {
      throw new RuntimeException(
        s"LEO-III did not exit within ${timeoutSeconds + ProcessGraceSeconds} seconds. " +
          s"The captured output is in $resultPath"
      )
    }
    if (leo.exitCode != 0) {
      throw new RuntimeException(
        s"LEO-III exited with status ${leo.exitCode}. The captured output is in $resultPath"
      )
    }

    println("Done.")
  }

  private def siblingOutputPath(inputPath: Path, suffix: String): Path = {
    val fileName = inputPath.getFileName.toString
    val extensionIndex = fileName.lastIndexOf('.')
    val baseName = if (extensionIndex > 0) fileName.substring(0, extensionIndex) else fileName
    inputPath.resolveSibling(s"${baseName}${suffix}.p")
  }

  private def runLeo(tptpPath: Path, launcher: String, timeoutSeconds: Int): LeoExecution = {
    val problemPath = tptpPath.toAbsolutePath.normalize().toString
    val leoArguments = Seq(problemPath, timeoutSeconds.toString, "THM")
    val commandParts = launcher +: leoArguments
    val command = describeCommand(launcher, tptpPath, timeoutSeconds)

    val processCommand = if (isWindows) {
      Seq("cmd.exe", "/d", "/c", "call") ++ commandParts
    } else {
      commandParts
    }

    val process = new ProcessBuilder(processCommand: _*)
      .redirectErrorStream(true)
      .start()

    val captured = new ByteArrayOutputStream()
    val outputReader = new Thread(new Runnable {
      override def run(): Unit = {
        val stream = process.getInputStream
        val buffer = Array.ofDim[Byte](8192)
        try {
          var read = stream.read(buffer)
          while (read != -1) {
            captured.write(buffer, 0, read)
            read = stream.read(buffer)
          }
        } finally {
          stream.close()
        }
      }
    }, "leo-iii-output-reader")

    outputReader.setDaemon(true)
    outputReader.start()

    val completed = process.waitFor(timeoutSeconds.toLong + ProcessGraceSeconds, TimeUnit.SECONDS)
    if (!completed) {
      process.destroy()
      if (!process.waitFor(2, TimeUnit.SECONDS)) {
        process.destroyForcibly()
        process.waitFor()
      }
    }

    outputReader.join()
    val outputText = new String(captured.toByteArray, StandardCharsets.UTF_8)
    val exitCode = if (completed) process.exitValue() else -1

    LeoExecution(command, outputText, exitCode, timedOut = !completed)
  }

  private def describeCommand(launcher: String, tptpPath: Path, timeoutSeconds: Int): String = {
    val arguments = Seq(launcher, tptpPath.toAbsolutePath.normalize().toString, timeoutSeconds.toString, "THM")
    arguments.map(value => if (value.exists(_.isWhitespace)) s"\"$value\"" else value).mkString(" ")
  }

  private def isWindows: Boolean =
    System.getProperty("os.name").toLowerCase(java.util.Locale.ROOT).contains("win")

  private def ensureTrailingNewline(value: String): String =
    if (value.endsWith("\n")) value else value + System.lineSeparator()
}
