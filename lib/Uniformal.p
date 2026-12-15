// the uniformal namespace contains all built in functions. Every file has direct access to it.
module Uniformal {
  // prints the string to stdout
  print: string -> ()
  // reads a string from stdin
  read: () -> string


//mathematical builtins
 sin: float -> float
 cos: float -> float
 tan: float -> float
 asin: float -> float
 acos: float -> float
 atan: float -> float
 sinh: float -> float
 cosh: float -> float
 tanh: float -> float

 log: float -> float
 log10: float -> float
 log2: float -> float

 pow: (float, float) -> float
 sqrt: float -> float


 //string builtins

 //appends the second parameter to the first one. returns a copy
  str_append: (string, string) -> string
  str_prepend: (string, string) -> string
  str_substr: (string, int, int) -> string
  //returns the number of bytes used by the given string
  str_len: string -> int



}
