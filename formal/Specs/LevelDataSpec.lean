set_option autoImplicit false

namespace LevelDataSpec

def levelMkData (hash : UInt64) (depth hasMVar hasParam : UInt32) : UInt64 :=
  (hash &&& (0xFFFFFFFF : UInt64)) |||
  (((hasMVar &&& (1 : UInt32)).toUInt64) <<< 32) |||
  (((hasParam &&& (1 : UInt32)).toUInt64) <<< 33) |||
  (((depth &&& (0xFFFFFF : UInt32)).toUInt64) <<< 40)

def levelDataHash (d : UInt64) : UInt64 :=
  d &&& 0xFFFFFFFF

def levelDataDepth (d : UInt64) : UInt64 :=
  d >>> 40

def levelDataHasMVar (d : UInt64) : UInt32 :=
  ((d >>> 32) &&& 1).toUInt32

def levelDataHasParam (d : UInt64) : UInt32 :=
  ((d >>> 33) &&& 1).toUInt32

end LevelDataSpec
