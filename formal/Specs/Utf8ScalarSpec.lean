set_option autoImplicit false

namespace Utf8ScalarSpec

def rtGetUtf8Size (b : UInt32) : UInt32 :=
  if (b &&& 0x80) == 0 then 1
  else if (b &&& 0xE0) == 0xC0 then 2
  else if (b &&& 0xF0) == 0xE0 then 3
  else if (b &&& 0xF8) == 0xF0 then 4
  else if (b &&& 0xFC) == 0xF8 then 5
  else if (b &&& 0xFE) == 0xFC then 6
  else 1

def charUtf8Size (cp : UInt32) : UInt32 :=
  if cp < 128 then 3
  else if cp < 2048 then 5
  else if cp < 65536 then 7
  else 9

def utf8Verify2 (b0 b1 : UInt32) : UInt32 :=
  if (b0 &&& 0x1E) != 0 && (b1 &&& 0xC0) == 0x80 then 1 else 0

def utf8Verify3 (b0 b1 b2 : UInt32) : UInt32 :=
  if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 then
    let v := ((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6)
    if v >= 2048 && (v < 0xD800 || v > 0xDFFF) then 1 else 0
  else 0

def utf8Verify4 (b0 b1 b2 b3 : UInt32) : UInt32 :=
  if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 then
    let v := ((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3F) <<< 12)
    if v >= 65536 && v < 1114112 then 1 else 0
  else 0

def utf8Assemble4Unchecked (b0 b1 b2 b3 : UInt32) : UInt32 :=
  ((b0 &&& 0x07) <<< 18) |||
  ((b1 &&& 0x3F) <<< 12) |||
  ((b2 &&& 0x3F) <<< 6) |||
  (b3 &&& 0x3F)

end Utf8ScalarSpec
