import Std.Data.TreeMap
import Std.Data.TreeSet
set_option autoImplicit false

-- 1. Std.TreeMap insert, overwrite, insertIfNew, erase (leaf/1-child/2-child/rebalance), get?, [k]?, getD, contains, foldl, toList, size
def buildMap (n : Nat) : Std.TreeMap Nat Nat :=
  (List.range n).foldl (fun m i => m.insert ((i * 37 + 13) % 150) (i + 1000)) ∅

def m0 : Std.TreeMap Nat Nat := buildMap 120

#guard m0.size == 120
#guard m0.contains ((5 * 37 + 13) % 150)
#guard !m0.contains 200
#guard m0.get? ((5 * 37 + 13) % 150) == some 1005
#guard m0[(5 * 37 + 13) % 150]? == some 1005
#guard m0[200]? == none
#guard m0.getD 200 77 == 77
#guard m0.getD ((5 * 37 + 13) % 150) 77 == 1005

def m1 : Std.TreeMap Nat Nat :=
  let m := m0.insert ((5 * 37 + 13) % 150) 9999
  m.insertIfNew ((6 * 37 + 13) % 150) 8888 |>.insertIfNew 250 42

#guard m1.size == 121
#guard m1.get? ((5 * 37 + 13) % 150) == some 9999
#guard m1.get? ((6 * 37 + 13) % 150) == some 1006
#guard m1.get? 250 == some 42

def m2 : Std.TreeMap Nat Nat :=
  (List.range 80).foldl (fun m i => m.erase ((i * 19 + 7) % 150)) m1

#guard m2.size == (m2.toList).length
#guard m2.foldl (fun acc k v => acc + k + v) 0 == m2.toList.foldl (fun acc p => acc + p.1 + p.2) 0
#guard
  let ks := m2.toList.map (·.1)
  (ks.zip (ks.drop 1)).all fun p => p.1 < p.2

#eval m2.size
#eval m2.foldl (fun acc k v => acc + k + v) 0
#eval m2.toList.take 10

-- 2. Custom comparator (descending order)
def revCmp (a b : Nat) : Ordering := compare b a

def rm0 : Std.TreeMap Nat String revCmp :=
  (List.range 40).foldl (fun m i => m.insert i s!"v{i}") ∅

def rm1 : Std.TreeMap Nat String revCmp :=
  [0, 5, 13, 19, 20, 39, 99].foldl (fun m k => m.erase k) rm0

#guard rm1.size == 34
#guard rm1.get? 13 == none
#guard rm1.get? 14 == some "v14"
#guard rm1.contains 38
#guard !rm1.contains 39

#eval (rm1.toList.map (·.1)).take 10
#eval rm1.foldl (fun acc k v => acc + k + v.length) 0

-- 3. Std.TreeSet
def s0 : Std.TreeSet Nat := (List.range 50).foldl (fun s i => s.insert (i * 3 % 50)) ∅
def s1 : Std.TreeSet Nat := [0, 3, 12, 27, 49, 100].foldl (fun s i => s.erase i) s0
#guard s1.size == 45
#guard s1.contains 15
#guard !s1.contains 12
#eval s1.foldl (fun acc x => acc + x) 0

-- 4. Array foldl / foldr / any with start/stop slices
def arr : Array Nat := #[10, 20, 30, 40, 50]
#guard arr.foldl (fun a b => a * 10 + b) 0 == 123450
#guard arr.foldl (fun a b => a + b) 0 1 4 == 90
#guard arr.foldl (fun a b => a + b) 0 3 1 == 0
#guard arr.foldl (fun a b => a + b) 0 2 99 == 120
#guard arr.foldr (fun x acc => x :: acc) [] == [10, 20, 30, 40, 50]
#guard arr.foldr (fun x acc => x :: acc) [] 4 1 == [20, 30, 40]
#guard arr.foldr (fun x acc => x :: acc) [] 99 3 == [40, 50]
#guard arr.foldr (fun x acc => x :: acc) [] 1 4 == []
#guard arr.any (· == 30) 1 4
#guard !arr.any (· == 50) 1 4
#guard !arr.any (· == 10) 1 5

-- 5. List loops
def xs : List Nat := [1, 2, 3, 4, 5, 6]
#guard xs.foldl (fun a b => a * 10 + b) 0 == 123456
#guard xs.foldr (fun a b => a :: b) [9] == [1, 2, 3, 4, 5, 6, 9]
#guard xs.map (· * 2) == [2, 4, 6, 8, 10, 12]
#guard xs.filter (· % 2 == 0) == [2, 4, 6]
#guard xs.filterMap (fun n => if n > 3 then some (n * 10) else none) == [40, 50, 60]
#guard xs.find? (· > 4) == some 5
#guard xs.find? (· > 9) == none
#guard xs.findSome? (fun n => if n == 3 then some (n + 100) else none) == some 103
#guard xs.findSome? (fun n => if n == 9 then some n else none) == none
#guard xs.any (· == 4)
#guard !xs.any (· == 9)
#guard xs.all (· < 10)
#guard !xs.all (· < 5)
#guard xs.elem 3
#guard !xs.elem 8
#guard xs.contains 6
#guard [1, 2] ++ [3, 4] == [1, 2, 3, 4]

-- 6. Nested record updates and multi-branch match with extra args
structure Box where
  a : Nat
  b : Nat
  c : Nat
  deriving BEq

def updBox (x : Box) (k : Nat) : Box :=
  { x with a := x.b + k, c := x.a + x.c }

def pickFn (n : Nat) : Nat → Nat → Nat :=
  match n with
  | 0 => fun x y => x + y
  | 1 => fun x y => x * y
  | 2 => fun x y => x - y
  | 3 => fun x y => x + y * 2
  | _ => fun x y => y

#guard updBox ⟨1, 2, 3⟩ 10 == ⟨12, 2, 4⟩
#guard pickFn 0 5 7 == 12
#guard pickFn 1 5 7 == 35
#guard pickFn 2 9 4 == 5
#guard pickFn 3 5 7 == 19
#guard pickFn 9 5 7 == 7

-- 7. 12-ctor inductive DecidableEq (match_on_same_ctor) + sparse wildcard match (H_REC)
inductive BigOp
  | a0 | a1 | a2 | a3 | a4 | a5
  | b1 (x : Nat)
  | b2 (x : Nat)
  | c1 (x y : Nat)
  | c2 (x y : Nat)
  | d0
  | e0
  deriving DecidableEq

def bigTag : BigOp → Nat
  | .a0 => 0
  | .b1 x => x + 10
  | .c1 x y => x + y + 100
  | _ => 999

#guard BigOp.a0 == BigOp.a0
#guard !(BigOp.a0 == BigOp.a1)
#guard BigOp.b1 7 == BigOp.b1 7
#guard !(BigOp.b1 7 == BigOp.b1 8)
#guard !(BigOp.b1 7 == BigOp.b2 7)
#guard BigOp.c1 3 4 == BigOp.c1 3 4
#guard !(BigOp.c1 3 4 == BigOp.c1 3 5)
#guard !(BigOp.c1 3 4 == BigOp.c2 3 4)
#guard bigTag .a0 == 0
#guard bigTag .a5 == 999
#guard bigTag (.b1 5) == 15
#guard bigTag (.c1 2 3) == 105
#guard bigTag (.c2 2 3) == 999

-- 8. Nested-List inductive (2-motive brecOn / brecOn_1)
inductive NTree
  | leaf (n : Nat)
  | node (op : BigOp) (kids : List NTree)

mutual
def NTree.same : NTree → NTree → Bool
  | .leaf a, .leaf b => a == b
  | .node o1 ks1, .node o2 ks2 => decide (o1 = o2) && NTree.sames ks1 ks2
  | _, _ => false
def NTree.sames : List NTree → List NTree → Bool
  | [], [] => true
  | a :: as, b :: bs => NTree.same a b && NTree.sames as bs
  | _, _ => false
end

mutual
def NTree.sum : NTree → Nat
  | .leaf n => n
  | .node o ks => bigTag o + NTree.sums ks
def NTree.sums : List NTree → Nat
  | [] => 0
  | t :: ts => NTree.sum t + NTree.sums ts
end

def nt1 : NTree := .node (.c1 1 2) [.leaf 5, .node (.b1 3) [.leaf 10, .leaf 20], .leaf 7]
def nt2 : NTree := .node (.c1 1 2) [.leaf 5, .node (.b1 3) [.leaf 10, .leaf 21], .leaf 7]

#guard NTree.same nt1 nt1
#guard !NTree.same nt1 nt2
#guard NTree.sum nt1 == 103 + 5 + 13 + 30 + 7
#guard NTree.sum nt2 == 103 + 5 + 13 + 31 + 7
#eval NTree.sum nt1

-- 9. Array.getD, Bool.decEq / instDecidableEqBool / decEq, List.flatten / List.flatMap
#guard arr.getD 0 999 == 10
#guard arr.getD 4 999 == 50
#guard arr.getD 5 999 == 999
#guard arr.getD 100 777 == 777
#guard decide (true = true)
#guard !decide (true = false)
#guard (Bool.decEq false false).decide
#guard !(Bool.decEq true false).decide
#guard !(@decEq Bool instDecidableEqBool true false).decide
#guard (@decEq Nat instDecidableEqNat 7 7).decide
#guard !(@decEq Nat instDecidableEqNat 7 8).decide
#guard [[1, 2], [], [3], [4, 5]].flatten == [1, 2, 3, 4, 5]
#guard ([] : List (List Nat)).flatten == []
#guard [1, 2, 3].flatMap (fun x => [x, x * 10]) == [1, 10, 2, 20, 3, 30]
#guard ([] : List Nat).flatMap (fun x => [x]) == []

-- 10. Over-applied ite / dite / cond and short-circuiting && / ||
def overIte (a b x : Nat) : Nat := (if a < b then (· + 10) else (· + 20)) x
def overDite (a b x : Nat) : Nat := (if _h : a < b then fun y => y + 1 else fun y => y + 2) x
def overCond (c : Bool) (x : Nat) : Nat := (cond c (· * 3) (· + 7)) x

#guard overIte 2 3 5 == 15
#guard overIte 5 3 5 == 25
#guard overDite 1 2 9 == 10
#guard overDite 2 1 9 == 11
#guard overCond true 4 == 12
#guard overCond false 4 == 11
#guard !(false && (arr[99]?.isSome))
#guard true || (arr[99]?.isNone)
#guard (arr[2]? == some 30) && (arr[9]? == none)

-- 11. Multi-motive sparse wildcard match on NTree (unused-IH NTree.rec)
def ntTag : NTree → Nat
  | .leaf 0 => 1
  | _ => 2

#guard ntTag (.leaf 0) == 1
#guard ntTag (.leaf 5) == 2
#guard ntTag nt1 == 2
#eval ntTag nt1

-- 12. Option.getD, Option.map, List.beq, Std.TreeMap.isEmpty, decidableGetElem? on Array & List
#guard (some 42).getD 9 == 42
#guard (none : Option Nat).getD 9 == 9
#guard ((some (· + 5)).getD (· + 1)) 10 == 15
#guard ((none : Option (Nat → Nat)).getD (· + 1)) 10 == 11
#guard (some 7).map (· * 3) == some 21
#guard (none : Option Nat).map (· * 3) == none
#guard ([1, 2, 3] == [1, 2, 3])
#guard !([1, 2, 3] == [1, 2, 4])
#guard !([1, 2] == [1, 2, 3])
#guard (["a", "b"] == ["a", "b"])
#guard (∅ : Std.TreeMap Nat Nat).isEmpty
#guard !m0.isEmpty
#guard arr[2]? == some 30
#guard arr[9]? == none
#guard [10, 20, 30][1]? == some 20
#guard [10, 20][5]? == none

-- 13. List.reverse and persistent Array.push across Bool-returning List.filter (arr_trail + F_MARK)
#guard [1, 2, 3, 4].reverse == [4, 3, 2, 1]
#guard ([] : List Nat).reverse == []
def baseArr : Array Nat := #[1, 2, 3]
#guard [10, 20, 30].filter (fun k => (baseArr.push k).size == 4 && (baseArr.push (k + 1))[3]? == some (k + 1)) == [10, 20, 30]
#guard baseArr.push 99 == #[1, 2, 3, 99]
#guard baseArr == #[1, 2, 3]

-- 14. Large persistent Array.push / set / pop rerooting and GC
def stepArr (a : Array Nat) (k : Nat) : Array Nat × Nat × Nat :=
  let s1 := a.push (k + 10000)
  let s2 := s1.push (k + 20000)
  (a.push k, s1.size, s2.size)

def loopTriple : Nat → Array Nat → Nat → Array Nat
  | 0, a, _ => a
  | n + 1, a, k =>
    let r := stepArr a k
    if r.2.1 == a.size + 1 && r.2.2 == a.size + 2 then
      loopTriple n r.1 (k + 1)
    else a

def tripleRes : Array Nat := loopTriple 1500 ((List.range 40).toArray) 100
#guard tripleRes.size == 1540
#guard tripleRes[0]? == some 0
#guard tripleRes[39]? == some 39
#guard tripleRes[40]? == some 100
#guard tripleRes[750]? == some 810
#guard tripleRes[1539]? == some 1599

def churnGc : Nat → String → Nat
  | 0, s => s.length
  | n + 1, s =>
    let t := (List.range 64).foldl (fun acc _ => acc.push 'a') ""
    churnGc n (if n % 2 == 0 then t else s)

def testPersistGc : Bool :=
  let base50 : Array (Option (String × List Nat)) :=
    ((List.range 50).map (fun i => some ("init", [i]))).toArray
  let b1 := base50.push (some ("b1", [1, 2]))
  let b2 := (base50.push (some ("b2", [3]))).push (some ("b2b", [4]))
  let b3 := (b2.set! 10 (some ("s10", [99]))).push (some ("b3", [5]))
  let b4 := b1.pop
  let gcLen := churnGc 8000 ""
  gcLen == 64 &&
  base50.size == 50 && b1.size == 51 && b2.size == 52 && b3.size == 53 && b4.size == 50 &&
  b3[10]? == some (some ("s10", [99])) &&
  b3[50]? == some (some ("b2", [3])) &&
  b3[51]? == some (some ("b2b", [4])) &&
  b3[52]? == some (some ("b3", [5])) &&
  base50[10]? == some (some ("init", [10])) &&
  base50[49]? == some (some ("init", [49])) &&
  base50[50]? == none &&
  b1[10]? == some (some ("init", [10])) &&
  b1[50]? == some (some ("b1", [1, 2])) &&
  b2[10]? == some (some ("init", [10])) &&
  b2[50]? == some (some ("b2", [3])) &&
  b2[51]? == some (some ("b2b", [4])) &&
  b2[52]? == none &&
  b4[10]? == some (some ("init", [10])) &&
  b4[49]? == some (some ("init", [49])) &&
  b4[50]? == none &&
  b3[0]? == some (some ("init", [0]))

#guard testPersistGc
