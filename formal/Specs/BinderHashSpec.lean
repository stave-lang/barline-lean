set_option autoImplicit false

namespace BinderHashSpec

def binderInfoHash (bi : UInt32) : UInt64 :=
  let b := bi &&& 255
  if b == 0 then 947
  else if b == 1 then 1019
  else if b == 2 then 1087
  else 1153

def binderIsExplicit (bi : UInt32) : UInt32 :=
  let b := bi &&& 255
  if b == 1 || b == 2 || b == 3 then 0 else 1

def binderIsImplicit (bi : UInt32) : UInt32 :=
  if (bi &&& 255) == 1 then 1 else 0

def binderIsStrictImplicit (bi : UInt32) : UInt32 :=
  if (bi &&& 255) == 2 then 1 else 0

def binderIsInstImplicit (bi : UInt32) : UInt32 :=
  if (bi &&& 255) == 3 then 1 else 0

end BinderHashSpec
