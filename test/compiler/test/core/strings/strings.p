
theory TH{
    dynString: string
    name: string

    //converts to Uniformal.append("fixed", name)
    address = "fixed: " + name
}
inst = TH{dynString = "fixed", name = "test"}


strings = () ->{

    Uniformal.print(inst.dynString)

    1
}
