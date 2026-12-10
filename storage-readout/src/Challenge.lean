/- Copyright (c) 2026 Mark Gladden and AbPh contributors. Apache-2.0. -/
module
public import Init.Data.Vector.OfFn
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
/-! ## Binary code and metered wire frontend -/
namespace C200.P6.Public
open Finset
def read {A : Type u} (w : ℕ) (v : Vector A n) (i : Fin n) (_default : A) : A × ℕ :=
  (v.get i, (i.val+1)*(w+2)+n*(w+2)+i.val+1)
def store {A : Type u} (w : ℕ) (xs : List (A × ℕ)) : List A × ℕ :=
  (xs.map Prod.fst, (xs.map Prod.snd).sum+xs.length*(w+2)+1)
def assemble {A : Type u} (w n : ℕ) (f : Fin n → A × ℕ) : Vector A n × ℕ :=
  (Vector.ofFn (fun i => (f i).1), (store w (List.ofFn f)).2+n*(w+2)+n*(n+1))
structure Ops (A : Type u) where
  zero : A
  one : A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  div : A → A → A
  nonzero : A → Bool
structure Equation (A : Type u) (n : Nat) where
  coeff : Vector A n
  rhs : A
def reduceWords (w : Nat) (op : Ops A) (p r : Equation A (n+1)) : Equation A n × Nat :=
  let rp := read w r.coeff 0 op.zero; let pp := read w p.coeff 0 op.zero
  let c := op.div rp.1 pp.1
  let out := assemble w n fun i =>
    let x := read w r.coeff i.succ op.zero; let y := read w p.coeff i.succ op.zero
    (op.sub x.1 (op.mul c y.1),x.2+y.2)
  (⟨out.1, op.sub r.rhs (op.mul c p.rhs)⟩,out.2+rp.2+pp.2+4*(w+2))
def dropWords (w : Nat) (op : Ops A) (r : Equation A (n+1)) : Equation A n × Nat :=
  let out := assemble w n fun i => read w r.coeff i.succ op.zero
  (⟨out.1,r.rhs⟩,out.2+2*(w+2))
def rowWidth (w n : Nat) := (n+1)*(w+2)
def dotWords (w : Nat) (op : Ops A) (v x : Vector A n) : A × Nat := let products := assemble w n fun i =>
    let a := read w v i op.zero; let b := read w x i op.zero
    (op.mul a.1 b.1,a.2+b.2)
  (products.1.toList.foldr op.add op.zero,products.2+2*rowWidth w n)
def tailWords (w : Nat) (op : Ops A) (v : Vector A (n+1)) : Vector A n × Nat :=
  assemble w n (fun i => read w v i.succ op.zero)
def prependWords (w : Nat) (op : Ops A) (head : A) (v : Vector A n) : Vector A (n+1) × Nat :=
  assemble w (n+1) (Fin.cases (head,0) fun i => read w v i op.zero)
def nextRows (w : Nat) (op : Ops A) (pivot : Option (Equation A (n+1)))
    (rows : List (Equation A (n+1))) : List (Equation A n) × Nat :=
  store (rowWidth w n) (rows.map fun r => match pivot with
    | some p => reduceWords w op p r
    | none => dropWords w op r)
def backWords (w : Nat) (op : Ops A) (p : Equation A (n+1)) (x : Vector A n) : A × Nat :=
  let tail := tailWords w op p.coeff; let d := dotWords w op tail.1 x
  let lead := read w p.coeff 0 op.zero
  (op.div (op.sub p.rhs d.1) lead.1,tail.2+d.2+lead.2+4*(w+2))
structure Paid (A : Type u) where
  data : A
  memory : Nat
  scalar : Nat
def pivotBoth (w : Nat) (op : Ops A) : List (Equation A (n+1)) → Paid (Option (Equation A (n+1)))
  | [] => ⟨none,1,0⟩
  | r::rs =>
    let a := read w r.coeff 0 op.zero; let mem := a.2+rowWidth w (n+1)+1
    if op.nonzero a.1 then ⟨some r,mem,1⟩
    else
      let tail := pivotBoth w op rs
      ⟨tail.data,tail.memory+mem,tail.scalar+1⟩
def affineScalars {A : Type u} (n rows : Nat) : Option (Equation A (n+1)) → Nat
  | none => 0
  | some _ => rows*(2*(n+1)+1)+(2*n+2)
def solveBoth (w : Nat) (op : Ops A) : {n : Nat} → List (Equation A n) → Paid (Vector A n)
  | 0,_ => ⟨#v[],0,0⟩
  | n+1,rows =>
    let p := pivotBoth w op rows; let down := nextRows w op p.data rows
    let x := solveBoth w op down.1
    let lead := match p.data with
      | none => (op.zero,0)
      | some q => backWords w op q x.data
    let answer := prependWords w op lead.1 x.data
    ⟨answer.1,p.memory+down.2+x.memory+lead.2+answer.2,
      p.scalar+x.scalar+affineScalars n rows.length p.data⟩
def lowerWords (w : Nat) (op : Ops A) {k t : Nat} (lead : A)
    (e : Vector A t) (v : Vector A ((k+1)+t)) : Vector A (k+t) × Nat :=
  assemble w (k+t) fun i =>
    let a := read w v ⟨i.val,i.isLt.trans_le (Nat.add_le_add_right (Nat.le_succ k) t)⟩ op.zero
    if h : k ≤ i.val then
      let b := read w e ⟨i.val-k,Nat.sub_lt_left_of_lt_add h i.isLt⟩ op.zero
      (op.sub a.1 (op.mul lead b.1),a.2+b.2+2*(k+t+1))
    else (a.1,a.2+2*(k+t+1))
def appendWords (w : Nat) (op : Ops A) (x : Vector A n) (lead : A) : Vector A (n+1) × Nat :=
  assemble w (n+1) fun i => if h:i.val<n then read w x ⟨i.val,h⟩ op.zero else (lead,0)
def quotientWords (w : Nat) (op : Ops A) {t : Nat} (e : Vector A t) :
    (k : Nat) → Vector A (k+t) → Vector A k × Nat
  | 0,_ => (#v[],0)
  | k+1,v =>
    let lead := read w v ⟨k+t,Nat.add_lt_add_right (Nat.lt_succ_self k) t⟩ op.zero
    let low := lowerWords w op lead.1 e v; let c := quotientWords w op e k low.1
    let ans := appendWords w op c.1 lead.1
    (ans.1,lead.2+low.2+c.2+ans.2)
def powerWords (w : Nat) (op : Ops A) (x : A) : (n : Nat) → Vector A n × A × Nat
  | 0 => (#v[],op.one,0)
  | n+1 =>
    let old := powerWords w op x n; let out := appendWords w op old.1 old.2.1
    (out.1,op.mul old.2.1 x,old.2.2+out.2+3*(w+2))
def makeWords (w : Nat) (op : Ops A) (b t : Nat) (x y : A) : Equation A (b+t) × Nat := let a := powerWords w op x b
  let e := powerWords w op x t; let coeff := assemble w (b+t) (Fin.addCases
    (fun i => read w a.1 i op.zero)
    (fun j =>
      let c := read w e.1 j op.zero
      (op.sub op.zero (op.mul y c.1),c.2+3*(w+2))))
  (⟨coeff.1,op.mul y e.2.1⟩,a.2.2+e.2.2+coeff.2+3*(w+2))
def makeAllWords (w k t : Nat) {n : Nat} (op : Ops A) (nodes samples : Vector A n) :
    List (Equation A ((k+t)+t)) × Nat :=
  let src := List.ofFn fun i : Fin n =>
    let a := read w nodes i op.zero; let y := read w samples i op.zero
    let r := makeWords w op (k+t) t a.1 y.1
    (r.1,r.2+a.2+y.2)
  let z := store (rowWidth w ((k+t)+t)) src
  (z.1,z.2+n*(n+1))
def matrixScalars (k t n : Nat) : Nat := n*(k+4*t+1)
def monicScalars (k t : Nat) : Nat := 2*k*t
def outerBoth (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) : Paid (Vector A k) :=
  let rows := makeAllWords w k t op nodes samples; let a := solveBoth w op rows.1
  let e := assemble w t (fun j => read w a.data (j.natAdd (k+t)) op.zero)
  let v := assemble w (k+t) (fun i => read w a.data (i.castAdd t) op.zero)
  let ans := quotientWords w op e.1 k v.1
  ⟨ans.1,rows.2+a.memory+e.2+v.2+ans.2+2*rowWidth w n,
    matrixScalars k t n+a.scalar+monicScalars k t⟩
def paidRuntime (setup primitive : Nat) (r : Paid A) : Nat := r.memory + setup + r.scalar*primitive
def binaryInversePrice (w : Nat) : Nat := 2^w*(10*w*w+w+1)
def binaryPrimitivePrice (w : Nat) : Nat := w+1+binaryInversePrice w+10*w*w+w+1
abbrev Bit := ZMod 2
abbrev Word (w:ℕ) := Vector Bit w
def atBit {w:ℕ} (a:Word w) (j:ℕ) : Bit := if h:j<w then a[j]'h else 0
def plus {w:ℕ} (a b:Word w) : Word w := Vector.ofFn fun i=>a.get i+b.get i
def lowerRow {k t : ℕ} (e : Word t) (v : Word ((k+1)+t)) : Word (k+t) := Vector.ofFn fun i =>
    let base := v.get ⟨i.val,i.isLt.trans_le (Nat.add_le_add_right (Nat.le_succ k) t)⟩
    let lead := v.get ⟨k+t,Nat.add_lt_add_right (Nat.lt_succ_self k) t⟩
    if h:k ≤ i.val then base - lead * e.get ⟨i.val-k,Nat.sub_lt_left_of_lt_add h i.isLt⟩ else base
def remain {w:ℕ} (g:Word w) : (n:ℕ)→Word (n+w)→Word w × ℕ
  | 0,v => (v.cast (Nat.zero_add w),0)
  | n+1,v => let (a,c):=remain g n (lowerRow g v); (a,c+2*w)
def productWide {w:ℕ} (a b:Word w) : Word (w+w) := Vector.ofFn fun n =>
  ∑ i ∈ range (n.val+1), atBit a i * atBit b (n.val-i)
def multiply {w:ℕ} (g a b:Word w) : Word w × ℕ := let (r,c):=remain g w (productWide a b)
  (r, (∑ i ∈ range (w+w),2*(i+1))+c)
def alphabet : (w:ℕ)→List (Word w)
  | 0 => [#v[]]
  | w+1 => let a:=alphabet w; a.map (fun x=>x.push 0) ++ a.map (fun x=>x.push 1)
def zeroWord (w:ℕ) : Word w := Vector.replicate w 0
def oneWord (w:ℕ) : Word w := Vector.ofFn fun i=>if i.val=0 then 1 else 0
def scan {α:Type*} (test:α→Bool×ℕ) : List α→Option α×ℕ
  | [] => (none,0)
  | x::xs => let b:=test x
             if b.1 then (some x,b.2+1) else let s:=scan test xs;(s.1,b.2+1+s.2)
def same {w:ℕ} (a b:Word w) : Bool×ℕ := (decide (a=b),w)
def productTest {w:ℕ} (g a b:Word w) : Bool×ℕ := let p:=multiply g a b;let e:=same p.1 (oneWord w);(e.1,p.2+e.2)
def seekMeter {w:ℕ} (g a:Word w) := scan (productTest g a) (alphabet w)
def detectFailure {w:ℕ} (g a:Word w) : Bool×ℕ := let z:=same a (zeroWord w)
  if z.1 then (false,z.2+1) else
    let s:=seekMeter g a;(!s.1.isSome,z.2+1+s.2)
def checkMeter {w:ℕ} (g:Word w) : Bool×ℕ := let s:=scan (detectFailure g) (alphabet w)
  (!s.1.isSome,s.2+1)
def setupMeter (w:ℕ) := scan checkMeter (alphabet w)
def reciprocal {w:ℕ} (g a:Word w) : Word w × ℕ := let b:=same a (zeroWord w)
  if b.1 then (zeroWord w,b.2+1) else
    let s:=seekMeter g a; (s.1.getD (zeroWord w),b.2+1+s.2)
def negate {w:ℕ} (a:Word w) : Word w := Vector.ofFn fun i=> -a.get i
def wordOps {w : ℕ} (g : Word w) : Ops (Word w) where
  zero := zeroWord w
  one := oneWord w
  add := plus
  sub := fun a b => plus a (negate b)
  mul := fun a b => (multiply g a b).1
  div := fun a b => (multiply g a (reciprocal g b).1).1
  nonzero := fun a => decide (a ≠ zeroWord w)
def fusedOuterReadout {w n : ℕ} (k t : ℕ) (nodes samples : Vector (Word w) n) :
    Vector (Word w) k × ℕ :=
  let setup := setupMeter w; let modulus := setup.1.getD (zeroWord w)
  let result := outerBoth w (wordOps modulus) k t nodes samples
  (result.data, paidRuntime setup.2 (binaryPrimitivePrice w) result)
end C200.P6.Public
namespace C200.P6.Public.Routing
open Finset
abbrev Cyclic (d : ℕ) := ZMod (2^d)
abbrev Reports (d k : ℕ) := Fin (k+1) → Cyclic d
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | d+1, n => decide (n % 2 = 1) :: bitsOf d (n / 2)
def value : List Bool → ℕ
  | [] => 0
  | a :: as => a.toNat + 2 * value as
def clip (w : ℕ) (xs : List Bool) : List Bool := xs.take w ++ List.replicate (w - (xs.take w).length) false
def add (a b : List Bool) (carry : Bool) : List Bool × ℕ := let width := max a.length b.length
  (bitsOf (width+1) (value a+value b+carry.toNat), 6*width)
def shift (w j : ℕ) (xs : List Bool) : List Bool := clip w (List.replicate j false ++ xs)
def plusMod (w : ℕ) (xs ys : List Bool) : List Bool × ℕ := let r := add xs ys false
  (clip w r.1, r.2+2*w+1)
def minusMod (w : ℕ) (xs ys : List Bool) : List Bool × ℕ := let r := add xs (ys.map not) true
  (clip w r.1, r.2+3*w+1)
def weights (w : ℕ) : ℕ → (List Bool × List Bool) × ℕ
  | 0 => ((clip w [], clip w [true]), 4*w+2)
  | j+1 =>
    let a := weights w j; let b := minusMod w a.1.2 (shift w 2 a.1.1)
    ((a.1.2, b.1), a.2+b.2+2*w+4)
def pack (w : ℕ) : (d : ℕ) → (Fin d → Bool) → List Bool × ℕ
  | 0, _ => (clip w [], 2*w+1)
  | n+1, bits =>
    let old := pack w n (fun i => bits i.castSucc)
    let a := weights w n; let x := shift w 1 old.1
    let r := if bits (Fin.last n) then plusMod w x a.1.2 else (x, 0)
    (r.1, old.2+a.2+r.2+2*w+4)
def invert : (d : ℕ) → List Bool → Vector Bool d × ℕ
  | 0, _ => (#v[], 0)
  | n+1, bits =>
    let y := clip (n+1) bits; let deep := y.headD false
    let a := weights (n+1) n
    let r := if deep then minusMod (n+1) y a.1.2 else (y, 0)
    let head := invert n r.1.tail
    (head.1.push deep, head.2+a.2+r.2+3*(n+1)+3)
def openExports (d : ℕ) {k : ℕ} (raw : Fin (k+1) → List Bool) :
    Vector (Vector Bool d) (k+1) × ℕ :=
  let rows := Vector.ofFn fun j : Fin (k+1) => invert d (raw j)
  (rows.map Prod.fst, ∑ j : Fin (k+1), (rows.get j).2)
def window {d k : ℕ} (ys : Vector (Vector Bool d) (k+1)) (a L : ℕ) (fit : a+L ≤ d) :
    Reports L k × ℕ :=
  let rows := Vector.ofFn fun j : Fin (k+1) =>
    pack L L (fun i => (ys.get j).get ⟨a+i.val,(Nat.add_lt_add_left i.isLt a).trans_le fit⟩)
  (fun j => (value (rows.get j).1 : Cyclic L), ∑ j : Fin (k+1), (rows.get j).2)
def place (b : ℕ) {n L : ℕ} (centers : Fin n → Cyclic L) :
    (Fin (n*L+b) → Bool) × ℕ :=
  let blocks := Vector.ofFn fun i : Fin n => invert L (bitsOf L (centers i).val)
  let head := fun p : Fin (n*L) =>
    let ij := finProdFinEquiv.symm p
    (blocks.get ij.1).1.get ij.2
  (Fin.append head (fun _ => false), (∑ i : Fin n, (blocks.get i).2)+n*(2*L+1)+b)
def reportSize (L k : ℕ) := (2^L)^(k+1)
structure ReadTable (L k m : ℕ) where
  carry : List (Reports L k)
  fibers : Vector Bool (reportSize L k)
  centers : Vector (Cyclic L) (2*m)
def compareWords (a b : List Bool) (tie : Bool) : Bool × ℕ :=
  (decide (value a < value b ∨ (value a = value b ∧ tie = true)),
    6*max a.length b.length)
def padRight (w:ℕ) (a:List Bool):List Bool :=a++List.replicate (w-a.length) false
def clampTape (w:ℕ) (a b:List Bool):List Bool×ℕ := let c:=compareWords a b true
  if c.1 then ([],c.2+2*(w+1)) else
    let t:=add a ((padRight w b).map (!·)) true
    (t.1.take w,c.2+t.2+4*(w+1))
def romAddress (h : ℕ) (address : List Bool) : Fin (2^h) := ⟨value address%2^h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩
def romFee (h : ℕ) := 4*(2^h-1)
def wireRead (h : ℕ) (table : Fin (2^h) → Bool) (address : List Bool) : Bool × ℕ :=
  (table (romAddress h address), romFee h)
def limbs : (n:ℕ)→(Fin n→List Bool)→List Bool
  | 0,_=>[]
  | n+1,f=>f 0 ++ limbs n (fun i=>f i.succ)
def flagW {L k:ℕ} (tab:Vector Bool (reportSize L k)) (v h:Reports L k) (x:Cyclic L) : Bool×ℕ := let rw:=bitsOf L x.val
  let q:=Vector.ofFn fun i:Fin (k+1)=>
    let a:=minusMod L (bitsOf L (v i).val) (bitsOf L (h i).val)
    let b:=minusMod L a.1 rw
    (b.1,a.2+b.2+5*L+1)
  let address:=limbs (k+1) (fun i=>(q.get i).1)
  let sizeEq : 2^((k+1)*L) = reportSize L k :=
    (congrArg (fun m => (2:ℕ)^m) (Nat.mul_comm (k+1) L)).trans (pow_mul (2:ℕ) L (k+1))
  let cells:=fun i:Fin (2^((k+1)*L))=>tab.get (Fin.cast sizeEq i)
  let go:=wireRead ((k+1)*L) cells address
  (go.1,go.2+∑i:Fin (k+1),(q.get i).2)
def wideROM (a H:ℕ) (t:Fin (2^a)→List Bool) (address:List Bool) : List Bool×ℕ :=
  let out:=Vector.ofFn fun j:Fin H=>wireRead a (fun i=>(t i)[j.val]?.getD false) address
  (List.ofFn fun j:Fin H=>(out.get j).1,∑j:Fin H,(out.get j).2)
def inWord {L:ℕ} (g:Cyclic L) := bitsOf L g.val
structure EndpointWord where
  bits:List Bool
  pay:ℕ
def anyWire {X:Type*} (p:X→Bool×ℕ) : List X→Bool×ℕ
  | []=>(false,0)
  | x::xs=>let r:=anyWire p xs;let z:=p x;(z.1||r.1,z.2+r.2+1)
def candidateWire {L k:ℕ} (b:Vector Bool (reportSize L k)) (hs:List (Reports L k))
    (v:Reports L k) (c:Cyclic L) : Bool×ℕ := anyWire (fun h=>flagW b v h c) hs
def firstWire {X:Type*} (p:X→Bool×ℕ) : List X→Option X×ℕ
  | []=>(none,0)
  | x::xs=>let z:=p x;if z.1 then (some x,z.2+1)
      else let r:=firstWire p xs;(r.1,z.2+1+r.2)
def hardWire {L k m:ℕ} (t:ReadTable L k m) (v:Reports L k) :=
  firstWire (fun i:Fin (2*m)=>candidateWire t.fibers t.carry v (t.centers.get i)) (List.finRange (2*m))
def eqBits : List Bool→List Bool→Bool×ℕ
  | [],[] => (true,1)
  | [],_::_ | _::_,[] =>(false,1)
  | a::as,b::bs=>let r:=eqBits as bs;(a==b && r.1,r.2+3)
def rank {V:Type} (h:ℕ) (flag:V→Bool) (check:V→Bool×ℕ) :List V→EndpointWord
  | []=>⟨[],1⟩
  | i::is=>
    let ck:=check i
    if flag i && ck.1 then ⟨[],ck.2+3⟩
    else
      let r:=rank h flag check is
      let a:=add [flag i] r.bits false
      ⟨a.1.take h,ck.2+r.pay+a.2+2*h+3⟩
def select {V:Type} (h t:ℕ) (flag:V→Bool) (label:V→List Bool) (fallback:List Bool):
    List V→List Bool→EndpointWord
  | [],_=>⟨fallback,t+1⟩
  | a::as,k=>
    if flag a then
      let eq:=compareWords k [] true
      if eq.1 then ⟨label a,eq.2+t+3⟩ else
        let d:=clampTape h k [true]
        let r:=select h t flag label fallback as d.1
        ⟨r.bits,eq.2+d.2+r.pay+2*h+t+4⟩
    else let r:=select h t flag label fallback as k;⟨r.bits,r.pay+2⟩
def fieldBits {w:ℕ} (a:Word w):List Bool:=a.toList.map (fun x=>decide (x=1))
def idBits {w:ℕ} (i:Fin (2*2^w)):List Bool:=bitsOf (w+2) i.val
def rawRank {w:ℕ} (a:Word w):EndpointWord:=
  rank (w+2) (fun _=>true) (fun v=>eqBits (fieldBits v) (fieldBits a)) (alphabet w)
def writeMap {w:ℕ} (keep:Vector Bool (2*2^w)) (a:Word w):EndpointWord:= let r:=rawRank a
  let k:=select (w+2) (w+2) keep.get idBits [] (List.finRange (2*2^w)) r.bits
  ⟨k.bits,r.pay+k.pay⟩
def readMap {w:ℕ} (keep:Vector Bool (2*2^w)) (i:Fin (2*2^w)):EndpointWord:=
  let r:=rank (w+2) keep.get
    (fun a=>eqBits (idBits a) (idBits i)) (List.finRange (2*2^w))
  let y:=select (w+2) w (fun _=>true) fieldBits (fieldBits (zeroWord w)) (alphabet w) r.bits
  ⟨y.bits,r.pay+y.pay⟩
def wordLabels :(w:ℕ)→List (List Bool)×ℕ
  | 0=>([[]],1)
  | w+1=>let r:=wordLabels w
          let a:=r.1.map (fun xs=>xs++[false]);let b:=r.1.map (fun xs=>xs++[true])
          (a++b,r.2+r.1.length*(4*(w+1)+4)+1)
def nodeMap {n:ℕ} (w:ℕ) (j:Fin n):EndpointWord:=
  select (w+2) w (fun _=>true) fieldBits (fieldBits (zeroWord w)) (alphabet w) (bitsOf (w+2) j.val)
def fromBits (w:ℕ) (x:List Bool):Word w:=Vector.ofFn fun i:Fin w=>if x[i.val]?.getD false then 1 else 0
def nodeOut {n:ℕ} (w:ℕ) (i:Fin n):Word w×ℕ:= let a:=nodeMap w i;(fromBits w a.bits,a.pay+w)
def centerRead {k L w:ℕ} (tab:ReadTable L k (2^w)) (keep:Vector Bool (2*2^w)) (a:Word w):Cyclic L×ℕ:=
  let q:=writeMap keep a
  let g:=fun i:Fin (2^(w+1))=>inWord (tab.centers.get (Fin.cast ((Nat.pow_succ 2 w).trans (Nat.mul_comm _ _)) i))
  let s:=wideROM (w+1) L g q.bits
  ((value s.1 : Cyclic L),q.pay+s.2+L)
def decOut {w:ℕ} (keep:Vector Bool (2*2^w)) (i:Fin (2*2^w)):Word w×ℕ:= let y:=readMap keep i;(fromBits w y.bits,y.pay+w)
def hardSymbol {w:ℕ} (keep:Vector Bool (2*2^w)):Option (Fin (2*2^w))→Word w×ℕ
  | none=>(zeroWord w,w)
  | some i=>decOut keep i
theorem blockFits {n : ℕ} (L b : ℕ) (i : Fin n) : L*i.val+L ≤ n*L+b :=
  calc
    L*i.val+L = L*(i.val+1) := (Nat.mul_succ L i.val).symm
    _ ≤ L*n := Nat.mul_le_mul_left L i.isLt
    _ = n*L := Nat.mul_comm L n
    _ ≤ n*L+b := Nat.le_add_right (n*L) b
def readReports {L k w n m b : ℕ} (tab : ReadTable L k (2^w))
    (keep : Vector Bool (2*2^w)) (z : ℕ) (raw : Fin (k+1) → List Bool) :
    Vector (Word w) m × ℕ :=
  let nodes := Vector.ofFn (nodeOut (n:=n) w)
  let opened := openExports (n*L+b) raw
  let block := fun i : Fin n => window opened.1 (L*i.val) L (blockFits L b i)
  let hit := fun i : Fin n => hardWire tab (block i).1
  let words := Vector.ofFn fun i : Fin n => hardSymbol keep (hit i).1
  let decoded := fusedOuterReadout m z (nodes.map Prod.fst) (words.map Prod.fst)
  (decoded.1, opened.2+(∑ i : Fin n, ((block i).2+(hit i).2))+decoded.2+
    ∑ i : Fin n, ((nodes.get i).2+(words.get i).2))
def horner {w : ℕ} (g : Word w) : (m : ℕ) → (Fin m → Word w) → Word w → Word w × ℕ
  | 0, _, _ => (zeroWord w, 0)
  | m+1, a, x =>
    let r := horner g m (fun i => a i.succ) x
    (Public.plus (a 0) (Public.multiply g x r.1).1, r.2+2)
def writeCommand {L k w n m b : ℕ} (tab : ReadTable L k (2^w))
    (keep : Vector Bool (2*2^w)) (msg : Fin m → Word w) : (Fin (n*L+b) → Bool) × ℕ :=
  let setup := setupMeter w; let modulus := setup.1.getD (zeroWord w)
  let nodes := Vector.ofFn (nodeOut (n:=n) w)
  let ev := Vector.ofFn fun i : Fin n => horner modulus m msg (nodes.get i).1
  let centers := Vector.ofFn fun i : Fin n => centerRead tab keep (ev.get i).1
  let out := place b (fun i : Fin n => (centers.get i).1)
  (out.1, out.2+(∑ i : Fin n, (ev.get i).2)*binaryPrimitivePrice w+setup.2+
    ∑ i : Fin n, ((nodes.get i).2+(centers.get i).2))
/-! ## Charged fixed-word division -/
def divide (b a : List Bool) : List Bool × List Bool × Nat := let denominator := value b
  let numerator := value a
  let q := if denominator = 0 then List.replicate a.length true
    else bitsOf a.length (numerator / denominator)
  let r := bitsOf b.length (numerator % denominator)
  (q, r, b.length + (a.length + q.count true) * (8 * b.length + 10))
end C200.P6.Public.Routing
/-! ## Paid scalar helpers -/
namespace C200.P6.Denotation
abbrev bits := C200.P6.Public.Routing.bitsOf
abbrev value := C200.P6.Public.Routing.value
abbrev romFee := C200.P6.Public.Routing.romFee
/-! ## Executed convolution table -/
abbrev DPSite (b : ℕ) := Option (Fin b × Bool)
abbrev DPSize (L k : ℕ) := (2^L)^(k+1)
def dpDigit : DPSite b → ℤ
  | none => 0
  | some (i, positive) => if positive then (i.val : ℤ)+1 else -((i.val : ℤ)+1)
def dpSites (b : ℕ) : List (DPSite b) :=
  none :: (List.ofFn (fun i => some (i, true)) ++ List.ofFn (fun i => some (i, false)))
def productMeter (a : List Bool) (width : ℕ) : ℕ × ℕ := a.foldr (fun bit state =>
    let sumWidth := max width (state.1+1)
    if bit then (sumWidth+1,state.2+6*sumWidth+1) else (state.1+1,state.2+1)) (0,0)
def cappedAccumulate (H : ℕ) (a b s : List Bool) : List Bool × ℕ := let prod := productMeter a b.length
  let width := max prod.1 s.length
  (bits (min H (width+1)) (value a*value b+value s),prod.2+6*width+H+1)
def dpWeight (L : ℕ) (i : ℕ) : ZMod (2^L) :=
  2^(L-(i+1))*((fun (s : ZMod (2^L) × ZMod (2^L)) => (s.2,s.2-4*s.1))^[i] (0,1)).2
def dpFetch (L H i : ℕ) (blank : Fin R) (read : Fin (k+1) → Fin R) (j : Fin R)
    (x : DPSite b) (bank : Vector (List Bool) (DPSize L k)) (s : Fin (DPSize L k)) :
    List Bool × ℕ :=
  let weight := dpWeight L i; let move := weight*(dpDigit x : ZMod (2^L))
  let address := ∑ r : Fin (k+1), (((s.val / (2^L)^r.val % 2^L : ℕ) : ZMod (2^L)) -
    (if j=blank then move else 0) + (if j=read r then move else 0)).val * (2^L)^r.val
  let accessWidth := (k+1)*L
  let siteFee := if dpDigit x < 0 then 13*L+3 else 2*L+1
  let weightFee := 6*L+3+i*(11*L+5)+(L-(i+1)); let mulFee := (productMeter (bits L weight.val) L).2+2*L+1
  (bank[address % DPSize L k]'(Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos L))) |>.take H,
    weightFee+siteFee+mulFee+2*L+1+2*(k+1)*(9*L+1)+4*accessWidth+1+
      H*(2*romFee accessWidth+2)+3*H+1)
def paidConvolution (L H i : ℕ) (blank : Fin R) (read : Fin (k+1) → Fin R) (j : Fin R)
    (a : DPSite b → List Bool) (bank : Vector (List Bool) (DPSize L k)) :
    Vector (List Bool) (DPSize L k) × ℕ :=
  let cells := Vector.ofFn fun s =>
    let fetch := fun x : DPSite b => dpFetch L H i blank read j x bank s
    (dpSites b).foldr (fun x rest =>
      let z := fetch x; let v := cappedAccumulate H (a x) z.1 rest.1
      (v.1,rest.2+v.2+z.2+2*H+1)) ([],H+1)
  (cells.map Prod.fst,∑ s : Fin (DPSize L k),(cells.get s).2)
def executeDP (L H : ℕ) (blank : Fin R) (read : Fin (k+1) → Fin R)
    (row : Fin R → DPSite b → List Bool) (steps : ℕ) : Vector (List Bool) (DPSize L k) × ℕ :=
  let start := (Vector.ofFn (fun s : Fin (DPSize L k) => if s.val=0 then [true] else []),
    DPSize L k*(2*((k+1)*L)+H+1))
  (List.range steps).foldl (fun state i =>
    (List.finRange R).foldl (fun prior j =>
      let step := paidConvolution L H i blank read j (row j) prior.1
      (step.1,prior.2+step.2)) state) start
def sourceDP (L : ℕ) (blank : Fin R) (read : Fin (k+1) → Fin R)
    (row : DPSite b → List Bool) : Vector (List Bool) (DPSize L k) × ℕ :=
  let H := b+L*(R*b)+1
  let q := executeDP L H blank read (fun _ x => (row x).take H ++ List.replicate (H-((row x).take H).length) false) L
  (q.1,R*((2*b+1)*(2*H+1))+q.2)
end C200.P6.Denotation
/-! ## Executed Gaussian row core -/
namespace C200.P6.Public.Gaussian
open Routing (EndpointWord add bitsOf clampTape compareWords divide value)
abbrev productLayout (w : Nat) (a : List Bool) := Denotation.productMeter a w
def product (a b : List Bool) : List Bool × Nat := let (w, c) := productLayout b.length a
  (bitsOf w (value a * value b), c)
def project (w g : Nat) (up : Bool) (p m d : List Bool) : EndpointWord := let (u, c) := clampTape w p m
  let a := if up && !(compareWords u d true).1 then d else u
  let (q, r, f) := divide d (List.replicate g false ++ a)
  let (v, s) := add q (if up && decide (value r ≠ 0) then [true] else []) false
  ⟨v.take (g+1), c+6*max u.length d.length+f+6*d.length+s+8*(w+g+2)⟩
def square (g : Nat) (up : Bool) (z : EndpointWord) : EndpointWord := let (p, c) := product z.bits z.bits
  let (t, f) := if up then add p (List.replicate g true) false else (p, 0)
  ⟨(t.drop g).take (g+1), z.pay+c+f+(if up then 5 else 3)*(g+2)⟩
def mulClip (w : Nat) (a b : List Bool) : List Bool × Nat := let (v,c) := product a b; (v.take w,c+w)
def addClip (w : Nat) (a b : List Bool) : List Bool × Nat := let (v,c) := add a b false; (v.take w,c+w)
structure Taylor where
  term : List Bool
  den : List Bool
  pos : List Bool
  neg : List Bool
  pay : Nat
def taylor (w : Nat) (a b : List Bool) : Nat → Taylor
  | 0 => ⟨[true],[true],[true],[],0⟩
  | n+1 =>
    let v := taylor w a b n; let (l, lc) := mulClip w b (bitsOf w (n+1))
    let (t, tc) := mulClip w v.term a; let (d, dc) := mulClip w v.den l
    let (p, pc) := mulClip w v.pos l; let (m, mc) := mulClip w v.neg l
    let (x, xc) := addClip w p (if n%2=0 then [] else t)
    let (y, yc) := addClip w m (if n%2=0 then t else [])
    ⟨t,d,x,y,v.pay+lc+tc+dc+pc+mc+xc+yc+3*(w+1)⟩
def kernel (A B H g r : Nat) (up : Bool) : EndpointWord := let S := 2*g+2
  let w := H+S*(H+S)+(S+2); let t := taylor w (bitsOf w A) (bitsOf w B) (2*g+1+up.toNat)
  let z := project w g up t.pos t.neg t.den
  (square g up)^[r] ⟨z.bits,t.pay+z.pay⟩
def raw (h p A D : Nat) (up : Bool) : EndpointWord := let w := h+p+2
  let (m, c) := product (bitsOf w p) (bitsOf w D); let (cut, cost) := compareWords m (bitsOf w A) true
  let r := p+1; let g := p+r+4
  let out := if cut then ⟨bitsOf (g+1) (if up then 2^(r+4) else 0),0⟩
    else kernel A (D*2^r) (h+r) g r up
  ⟨out.bits,c+cost+3*w+2*(g+1)+out.pay⟩
/-! ## Gaussian row and normalization -/
open Finset
abbrev AddressWord := List Bool × Nat × Nat
def combine (op : Nat → List Bool → List Bool → List Bool × Nat)
    (a b : AddressWord) : AddressWord :=
  let w := 2*a.2.2+b.2.2+2; let (r,f) := op w a.1 b.1
  (r,a.2.1+b.2.1+f,w)
def addAddress := combine fun w a b => let (r,c) := add a b false; (r,c+2*w)
def mulAddress := combine fun w a b => let (r,c) := product a b; (r,c+2*w)
def subAddress := combine clampTape
def maxAddress := combine fun w a b => let (keepB,c) := compareWords a b true
                                       (if keepB then b else a,c+2*w)
def address (x y t : Rat) (z : Int) (h : Nat) (far : Bool) : AddressWord × AddressWord :=
  let pin := fun n => (bitsOf h n,h,h)
  let scale := mulAddress (pin x.den) (pin y.den)
  let arms := fun (u : Rat) (den : Nat) =>
    (addAddress (mulAddress (pin u.num.toNat) (pin den)) (mulAddress (pin (-z).toNat) scale),
     addAddress (mulAddress (pin (-u.num).toNat) (pin den)) (mulAddress (pin z.toNat) scale))
  let dist := fun u d rev => let (a,b) := arms u d
                              if far then addAddress (subAddress a b) (subAddress b a)
                              else if rev then subAddress b a else subAddress a b
  let m := maxAddress (dist x y.den false) (dist y x.den true); let one : AddressWord := ([true],1,1)
  (mulAddress (mulAddress m m) (pin t.den),
   mulAddress (addAddress one one) (mulAddress (mulAddress scale scale) (pin t.num.natAbs)))
def endpoint (x y t : Rat) (z : Int) (h p : Nat) (far up : Bool) : EndpointWord := let (a,d) := address x y t z h far
  let w := (if far then 3565 else 1189)*(h+1)
  let r := raw w p (value a.1) (value d.1) up
  ⟨r.bits,a.2.1+d.2.1+2*(w+1)+r.pay⟩
abbrev Sites (b : Nat) := Option (Fin b × Bool)
def site {b : Nat} : Sites b → Int
  | none => 0
  | some (i,s) => if s then i.val+1 else -((i.val : Int)+1)
def sumWords (w : Nat) (xs : List (List Bool)) : EndpointWord := xs.foldr (fun a old =>
    let (r,f) := add a old.bits false
    ⟨r.take w,old.pay+f+2*(w+1)⟩) ⟨[],0⟩
def normalize (b : Nat) (c : Sites b → EndpointWord × EndpointWord) : (Sites b → List Bool) × Nat := let w := 6*b+20
  let sites := none :: (List.ofFn (fun i : Fin b => some (i,true)) ++
    List.ofFn (fun i : Fin b => some (i,false)))
  let t := sumWords w (bitsOf w (2*2^(b+1+4)) :: sites.map (fun i => (c i).2.bits))
  let q := fun i => divide t.bits (List.replicate b false ++ (c i).1.bits)
  let z := sumWords w (sites.map (fun i => (q i).1))
  let (r,rc) := clampTape w (bitsOf w (2^b)) z.bits; let (v,vc) := add (q none).1 r false
  (fun i => if i=none then v else (q i).1,
    (∑ i, ((c i).1.pay+(c i).2.pay+(q i).2.2))+t.pay+z.pay+rc+vc+40*(2*b+2)^2*(w+1))
def row (low high cold hot : Rat) (b H : Nat) : (Sites b → List Bool) × Nat :=
  normalize b fun i => (endpoint low high cold (site i) (H+b+1) b true false,
    endpoint low high hot (site i) (H+b+1) b false true)
end C200.P6.Public.Gaussian
/-! ## Finite name machine -/
namespace C200.Protected.Tape
inductive Direction | left | right | stay
inductive Instruction (n : ℕ)
  | halt
  | write (next : Fin (n+1)) (cell : Option Bool) (mv : Direction)
      (emit : Option Bool) (neg : Bool)
structure Program where
  statesMinusOne : ℕ
  next : Fin (statesMinusOne+1) → Option Bool → Instruction statesMinusOne
structure Snapshot (n : ℕ) where
  control : Fin (n+1)
  before : List (Option Bool)
  cell : Option Bool
  after : List (Option Bool)
  bits : List Bool
  negative : Bool
  stopped : Bool
def initial (n b : ℕ) : Snapshot n := ⟨⟨0, Nat.zero_lt_succ n⟩, [], some false, List.replicate b (some true), [], false, false⟩
def advance (P : Program) (s : Snapshot P.statesMinusOne) : Snapshot P.statesMinusOne :=
  if s.stopped then s else
  match P.next s.control s.cell with
  | .halt => {s with stopped := true}
  | .write q cell mv emit neg =>
    let base := {s with control := q, cell := cell, bits := emit.elim s.bits (fun bit => bit :: s.bits), negative := neg}
    match mv with
    | .stay => base
    | .left => {base with before := base.before.tail, cell := base.before.head?.join, after := cell :: base.after}
    | .right => {base with before := cell :: base.before, cell := base.after.head?.join, after := base.after.tail}
def execute (P : Program) (b t : ℕ) : Snapshot P.statesMinusOne := (advance P)^[t] (initial P.statesMinusOne b)
def unsigned : List Bool → ℕ := List.rec 0 (fun a _ total => a.toNat + 2 * total)
def signed (s : Snapshot n) : ℤ := if s.negative then -(unsigned s.bits : ℤ) else unsigned s.bits
structure Name (x : ℝ) where
  program : Program
  coefficient : ℕ
  exponent : ℕ
  halts : ∀ b, (execute program b (coefficient*(b+1)^exponent)).stopped = true
  accuracy : ∀ b,
    |((signed (execute program b (coefficient*(b+1)^exponent)) : ℤ) : ℝ) - 2^b*x| ≤ 1
def gas (P : Name x) (b : ℕ) : ℕ := P.coefficient*(b+1)^P.exponent
def emission (P : Name x) (b : ℕ) : Snapshot P.program.statesMinusOne := execute P.program b (gas P b)
def endpoint (P : Name x) (p : ℕ) (upper : Bool) : ℚ := let z := signed (emission P (p+2))
  ((if upper then 2*z+3 else 2*z-3 : ℤ) : ℚ) / (2^(p+3):ℕ)
def endpointInputFee (P : Name x) (p : ℕ) : ℕ := let b := p+2
  let g := gas P b
  (b+1)+g+2*(g+1)
end C200.Protected.Tape
/-! ## Frame guards -/
namespace C200.P6.Public.NameGuard
open Routing (EndpointWord add bitsOf clampTape)
open C200.Protected.Tape
abbrev GuardWord := Gaussian.AddressWord
abbrev addWord := Gaussian.addAddress
abbrev subWord := Gaussian.subAddress
def arm (z : Int) (h : Nat) (up pos : Bool) : GuardWord :=
  let pin := fun b => (bitsOf h (if b then z.toNat else (-z).toNat),h,h)
  let one : GuardWord := ([true],1,1); let three := addWord (addWord one one) one
  let widened := fun b => addWord (addWord (pin b) (pin b)) (if b=up then three else ([],1,1))
  subWord (widened pos) (widened (!pos))
structure Ends where
  positive : EndpointWord
  negative : EndpointWord
  denominator : List Bool
def guards (z : Int) (h p : Nat) (up : Bool) : Ends := let a := arm z h up true; let b := arm z h up false
  ⟨⟨a.1,a.2.1⟩,⟨b.1,b.2.1⟩,List.replicate (p+3) false ++ [true]⟩
def guardFee (e : Ends) : Nat := e.positive.pay+e.negative.pay+e.denominator.length
def frameFee (P : Name x) (p : Nat) : Nat := let z := signed (emission P (p+2)); let h := gas P (p+2)+1
  endpointInputFee P p+guardFee (guards z h p false)+guardFee (guards z h p true)
end C200.P6.Public.NameGuard
/-! ## Exact native table and codebook generation -/
namespace C200.P6.Public.Post
open Finset
open C200.P6.Denotation
abbrev mulProfile := Denotation.productMeter
def dotProfile {A : Type*} (W : ℕ) (a : A → List Bool) (bWidth : A → ℕ)
    (xs : List A) : ℕ × ℕ :=
  xs.foldr (fun i (w,c) =>
    let p := mulProfile (a i) (bWidth i); let width := max p.1 w
    (min (width+1) W,c+p.2+6*width+W+1)) (0,0)
def gatedSum (W n : ℕ) (a : Fin n → List Bool) (g : Fin n → Bool × ℕ) : List Bool × ℕ :=
  (bits W (∑ i, if (g i).1 then value (a i) else 0),
    (dotProfile W a (fun _ => 1) (List.finRange n)).2+(∑ i,(g i).2)+2*W+1)
abbrev Cyclic (L : ℕ) := ZMod (2^L)
def residues (L : ℕ) : List (Cyclic L) := (List.range (2^L)).map fun i : ℕ => i
def riskFee (L H : ℕ) := 9*L+1+H*romFee L
def rivalAt {L : ℕ} (t : Fin (2^L) → List Bool) (x : Cyclic L) : List Bool := t ⟨x.val,x.val_lt⟩
def wideTotal (W n : ℕ) (f : Fin n → List Bool × ℕ) : List Bool × ℕ :=
  gatedSum W n (fun i => (f i).1) (fun i => (true,(f i).2))
def score {L j : ℕ} (H W : ℕ) (t : Fin (2^L) → List Bool)
    (centers : Vector (Cyclic L) j) (x : Cyclic L) : List Bool × ℕ :=
  wideTotal W j fun i =>
    (bits W (value (rivalAt t (x-centers.get i))+value (rivalAt t (centers.get i-x))),
      2*riskFee L H+10*W+1)
def chooseCenter {L : ℕ} (f : Cyclic L → List Bool × ℕ) : Cyclic L :=
  (residues L).foldl (fun a b => if value (f a).1 ≤ value (f b).1 then a else b) 0
def book {L : ℕ} (H W : ℕ) (t : Fin (2^L) → List Bool) : (j : ℕ) → Vector (Cyclic L) j × ℕ
  | 0 => (#v[],0)
  | j+1 =>
    let old := book H W t j; let f := score H W t old.1
    let next := chooseCenter f
    let scans := ((residues L).map (fun x => (f x).2+6*W+(W+L)+1)).sum
    (old.1.push next,old.2+(f 0).2+scans+L*(j+1)+1)
def kept {L m : ℕ} (H W : ℕ) (t : Fin (2^L) → List Bool)
    (centers : Vector (Cyclic L) (2*m)) : Vector Bool (2*m) × ℕ :=
  let total := wideTotal W (2^L) fun i => (t i,(t i).length)
  let factor := 2*(2*m-1); let rhs := mulProfile (bits W factor) W
  let rows := fun i : Fin (2*m) =>
    let row := gatedSum W (2*m) (fun j => rivalAt t (centers.get j-centers.get i))
      (fun j => (decide (i≠j),riskFee L H))
    let lhs := mulProfile (bits W (2^L)) W
    (decide (((2^L)%2^W)*value row.1 ≤ (factor%2^W)*value total.1),
      row.2+lhs.2+6*max lhs.1 rhs.1+W+1)
  (Vector.ofFn fun i => (rows i).1,total.2+rhs.2+W+1+∑ i,(rows i).2)
/-! ## Ranked fibers, signed carries and rivals -/
def reportCount (L k : ℕ) := (2^L)^(k+1)
abbrev Reports (L k : ℕ) := Fin (k+1) → Cyclic L
def reportIndex {L k : ℕ} (v : Reports L k) : Fin (reportCount L k) :=
  finFunctionFinEquiv (fun i => ⟨(v i).val,(v i).val_lt⟩)
def reportLabel {L k : ℕ} (i : Fin (reportCount L k)) : Reports L k := fun j => (finFunctionFinEquiv.symm i j).val
def merge {A : Type*} (le : A → A → Bool) : List A → List A → List A × ℕ
  | [],ys => (ys,0)
  | xs,[] => (xs,0)
  | x::xs,y::ys =>
    if le x y then let r := merge le xs (y::ys); (x::r.1,r.2+1)
    else let r := merge le (x::xs) ys; (y::r.1,r.2+1)
theorem splitLeftShort (n : ℕ) : (n+2+1)/2 < n+2 :=
  (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 1)).2
    (calc n+2+1 < (n+2)+(n+2) := Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (n+2)
          _ = (n+2)*2 := (Nat.mul_two (n+2)).symm)
def mergeSort {A : Type*} (le : A → A → Bool) (xs : List A) : List A × ℕ :=
  match xs with
  | [] => ([],0)
  | [x] => ([x],0)
  | a::b::l =>
    let split := List.MergeSort.Internal.splitInTwo ⟨a::b::l,rfl⟩
    have _leftShort : split.1.val.length < (a::b::l).length :=
      Eq.mpr (congrArg (fun len => len < l.length+2) split.1.2) (splitLeftShort l.length)
    have _rightShort : split.2.val.length < (a::b::l).length :=
      Eq.mpr (congrArg (fun len => len < l.length+2) split.2.2)
        (Nat.div_lt_self (Nat.zero_lt_succ (l.length+1)) (Nat.lt_succ_self 1))
    let left := mergeSort le split.1; let right := mergeSort le split.2
    let out := merge le left.1 right.1
    (out.1,left.2+right.2+out.2)
termination_by xs.length
decreasing_by all_goals first | exact _leftShort | exact _rightShort
def rankCell {L k : ℕ} (H cap : ℕ) (t : Fin (reportCount L k) → List Bool) (v : Reports L k) :
    Bool × ℕ :=
  let pack := fun x => Fin.cons x (fun j : Fin k => x+(v j.succ-v 0))
  let mass := fun x => value (t (reportIndex (pack x)))
  let ranked := mergeSort (fun a b => decide (mass b ≤ mass a)) (residues L)
  let took := ranked.1.take cap; let full := (k+1)*L
  let compareFee := 2*(k*(8*L+1))+2*(H*(4*reportCount L k)+2*full+1)+6*H
  (took.any (fun x => decide (x=v 0)),k*(9*L+1)+ranked.2*(compareFee+2*L+2)+took.length*(12*L+2))
def fibers {L k : ℕ} (H cap : ℕ) (t : Fin (reportCount L k) → List Bool) :
    Vector Bool (reportCount L k) × ℕ :=
  let row := fun i => rankCell H cap t (reportLabel i)
  (Vector.ofFn fun i => (row i).1,∑ i,(row i).2)
def carryTable {L : ℕ} (k J : ℕ) (g h : Cyclic L) : List (Reports L k) × ℕ := let coeff := List.range (2*J+1)
  let offset := fun i : ℕ => (i:Cyclic L)-(J:Cyclic L)
  let signed := fun x => coeff.any (fun i => coeff.any (fun j => decide (offset i*g+offset j*h=x)))
  let valid := fun v : Reports L k => (List.finRange (k+1)).all (fun i => signed (v i))
  let price := fun i => (mulProfile (bits L (offset i).val) L).2
  let trial := fun i j => 2*(9*L+1)+price i+price j+2*(2*L+1)+(8*L+1)+(12*L+1)
  let scalar := (coeff.map (fun i => (coeff.map (fun j => trial i j+1)).sum+1)).sum
  (((List.finRange (reportCount L k)).map reportLabel).filter valid,
    reportCount L k*((k+1)*(scalar+1)+2*((k+1)*L)+1))
def rivals {L k : ℕ} (H : ℕ) (t : Fin (reportCount L k) → List Bool)
    (fiber : Vector Bool (reportCount L k)) (carry : List (Reports L k)) :
    Vector (List Bool) (2^L) × ℕ :=
  let differences := carry.flatMap (fun a => carry.map fun b => b-a)
  let candidateFee := differences.length*(romFee ((k+1)*L)+(k+1)*(23*L+3)+1)
  let row := fun i : Fin (2^L) => gatedSum H (reportCount L k) t fun v =>
    (differences.any (fun h => fiber.get (reportIndex (fun j => reportLabel v j-h j-(i.val:Cyclic L)))),candidateFee)
  (Vector.ofFn fun i => (row i).1,
    carry.length^2*((k+1)*(9*L+1))+∑ i,(row i).2)
def thresholdSearch (H den target : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,high => (high,0)
  | fuel+1,low,high =>
    let terminalFee := 6*H+6*(H+1)+1
    if high≤low+1 then (high,terminalFee)
    else
      let mid := (low+high)/2; let powFee := 2*H+1+den*((mulProfile (bits H mid) H).2+4*H+2)
      let next := if target ≤ mid^den%2^H then thresholdSearch H den target fuel low mid
                  else thresholdSearch H den target fuel mid high
      (next.1,next.2+terminalFee+6*H+(2*H+1)+powFee+6*H+1)
def threshold (num den L : ℕ) : ℕ × ℕ := let a := num*L
  let H := a*(den+1)+1; let out := thresholdSearch H den (2^a) a 0 (2^a)
  (out.1,out.2+6*H+3)
/-! ## Table, flags and fee -/
structure Generated (L k w : ℕ) where
  table : Routing.ReadTable L k (2^w)
  flags : Vector Bool (2*2^w)
  fee : ℕ
def generate {L k : ℕ} (w H num den d : ℕ) (raw : Vector (List Bool) (reportCount L k))
    (g h : Cyclic L) : Generated L k w :=
  let wide := H+L+w+5
  let mass := raw.map (fun x => bits H (value x))
  let cap := threshold num den L
  let fiber := fibers H cap.1 mass.get
  let carry := carryTable k (d^2) g h
  let risk := rivals H mass.get fiber.1 carry.1
  let centers := book H wide risk.1.get (2*2^w)
  let fixed := kept H wide risk.1.get centers.1
  ⟨⟨carry.1,fiber.1,centers.1⟩,fixed.1,
    2*H*reportCount L k+cap.2+fiber.2+carry.2+risk.2+centers.2+fixed.2⟩
end C200.P6.Public.Post
/-! ## Same paid setup as the native stream -/
namespace C200.P6.Public.Setup
open C200.Protected.Tape
def blockLength (M D : ℕ) : ℕ := ((D+1).log2+1)*M
def schedule (r : ℚ) (n : ℕ) : ℕ := r.num.natAbs*n/r.den
def precision (prec L : ℕ) : ℕ := 2*(prec*L)
def carryWeight (L : ℕ) : ℕ → Routing.Cyclic L
  | 0 => 0
  | j+1 => Denotation.dpWeight L j
structure Prepared (L k w p : ℕ) where
  row : Gaussian.Sites p → List Bool
  post : Post.Generated L k w
  labels : List (List Bool)
  fee : ℕ
def setupPipeline (U : Name u) (Temp : Name T) (k : ℕ) (ri : ℚ)
    (M prec num den A D : ℕ) :
    Prepared (blockLength M D) k (schedule ri (blockLength M D)) (precision prec (blockLength M D)) :=
  let L := blockLength M D; let d := (D/L)*L+D%L
  let w := schedule ri L; let p := precision prec L
  let row := Gaussian.row (endpoint U p false) (endpoint U p true)
    (endpoint Temp p false) (endpoint Temp p true) p (A*(p+1))
  let dp := Denotation.sourceDP (k:=k) L (0 : Fin (k+2)) Fin.succ row.1
  let post := Post.generate w (p+L*((k+2)*p)+1) num den d dp.1 (carryWeight L L) (carryWeight L (L-1))
  let labels := Routing.wordLabels w
  ⟨row.1,post,labels.1,
    (k+2)*row.2+post.fee+dp.2+labels.2+NameGuard.frameFee U p+NameGuard.frameFee Temp p⟩
end C200.P6.Public.Setup
/-! ## Integer charge and capacity -/
namespace C200.RegistrySurface
open Finset Filter
open scoped ENNReal Topology
noncomputable section
def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => F (n+1) - 4 * F n
abbrev G (d : ℕ) := ZMod (2^d)
def raw : (d : ℕ) → (Fin d → ℤ) → ℤ
  | 0, _ => 0
  | d+1, x => 2*raw d (fun i => x i.castSucc) + F (d+1)* x (Fin.last d)
def Q {d : ℕ} (x : Fin d → ℤ) : G d := (raw d x : ℤ)
def bitTerm (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2
def binaryFiber (x y : ℝ) := bitTerm x + bitTerm y - bitTerm (x+y)
def rawIntegerMass (w : ℤ → ℝ≥0∞) {d : ℕ} (x : Fin d → ℤ) : ℝ≥0∞ := ∏ i,w (x i)
def epush {A B : Type*} (w : A → ℝ≥0∞) (f : A → B) (b : B) : ℝ≥0∞ := by
  classical
  exact ∑' a, if f a=b then w a else 0
def integerCharge (w : ℤ → ℝ≥0∞) (d : ℕ) : G d → ℝ≥0∞ := epush (rawIntegerMass w) (Q (d:=d))
def chargeMass (w : ℤ → ℝ≥0∞) (d : ℕ) (g : G d) : ℝ := (integerCharge w d g).toReal
def halfEquivocation (d : ℕ) (p : G (d+1) → ℝ) := (∑ x,binaryFiber (p x) (p (x+((2:ℤ)^d : ℤ))))/2
def integerCapacity (w : ℤ → ℝ≥0∞) : ℝ := ⨅ d : ℕ, 1-halfEquivocation d (chargeMass w (d+1))
def boltzmann (u T : ℝ) (n : ℤ) := Real.exp (-((n:ℝ)-u)^2/(2*T))
def thermalSite (u T : ℝ) (n : ℤ) : ℝ≥0∞ := ENNReal.ofReal (boltzmann u T n / ∑' m,boltzmann u T m)
end
end C200.RegistrySurface
/-! ## Native sparse marked read and counter -/
noncomputable section
namespace C200.P6Physical
open C200.RegistrySurface MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
abbrev State (d : ℕ) := Fin (d + 2) → ℤ
abbrev Kernel (X : Type*) := X → X → ℝ≥0∞
def signedProposal {I X : Type*} [AddCommGroup X]
    (weight : I → ℝ≥0∞) (move : I → X) (z : X) : ℝ≥0∞ :=
  ∑' i, weight i * (2⁻¹ * PMF.pure (move i) z + 2⁻¹ * PMF.pure (-move i) z)
def metropolis {X : Type*} [AddCommGroup X]
    (mass displacement : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  let accepted z := displacement (z - x) * min 1 (mass z / mass x)
  accepted y + (1 - ∑' z, accepted z) * PMF.pure x y
def tickPower {X : Type*} (row : Kernel X) : ℕ → Kernel X
  | 0, x, y => PMF.pure x y
  | n + 1, x, y => ∑' z, tickPower row n x z * row z y
def heat {X : Type*} (row : Kernel X) (clock time : ℝ≥0) (x y : X) : ℝ≥0∞ :=
  ∑' n : ℕ, (poissonMeasure (clock * time)).toPMF n * tickPower row n x y
def gibbs {N : ℕ} (u T : ℝ) (x : Fin N → ℤ) : ℝ≥0∞ := rawIntegerMass (thermalSite u T) x
def delta (site target : ℕ) : ℤ := if target = site then 1 else 0
def triple (N start : ℕ) (i : Fin N) : ℤ :=
  2 * delta i.val start - delta i.val (start + 1) + 2 * delta i.val (start + 2)
def unit (N site : ℕ) (i : Fin N) : ℤ := delta i.val site
abbrev OldLabel (d : ℕ) := Fin d ⊕ Fin 2
def oldMove (d : ℕ) : OldLabel d → State d := Sum.elim (fun j => triple (d + 2) j.val) (fun i => unit (d + 2) i.val)
def oldWeight {d : ℕ} (_ : OldLabel d) : ℝ≥0∞ := ((d + 2 : ℕ) : ℝ≥0∞)⁻¹
def oldHold {d : ℕ} (u T : ℝ) (t : ℝ≥0) : Kernel (State d) :=
  heat (metropolis (gibbs u T) (signedProposal oldWeight (oldMove d)))
    ((2 * (d + 2 : ℕ) : ℕ) : ℝ≥0) t
def patches (d m : ℕ) : List ℕ := let N := d + 2
  let count := (m + 2) / 3
  List.replicate (N % count) (N / count + 1 - 3) ++
    List.replicate (count - N % count) (N / count - 3)
def Contact : List ℕ → Type
  | [] => Fin 0
  | _ :: tail => Fin 3 ⊕ Contact tail
def contactSite : (patches : List ℕ) → Contact patches → ℕ
  | [], i => Fin.elim0 i
  | n :: _, .inl i => if i = 0 then 0 else if i = 1 then 1 else n + 2
  | n :: tail, .inr i => n + 3 + contactSite tail i
abbrev ReadLabel (d m : ℕ) := Fin d ⊕ Contact (patches d m)
def extraSites (d m : ℕ) : ℕ := 3 * (patches d m).length - 2
def clockBase (d m : ℕ) (η : ℝ) : ℝ := d + 2 + η * (extraSites d m : ℝ)
def readClock (d m : ℕ) (η : ℝ) : ℝ≥0 := (2 * clockBase d m η).toNNReal
def readIntensity {d m : ℕ} (η : ℝ) : ReadLabel d m → ℝ :=
  Sum.elim (fun _ => 1) (fun c => if contactSite (patches d m) c < 2 then 1 else η)
def readWeight {d m : ℕ} (η : ℝ) (label : ReadLabel d m) : ℝ≥0∞ :=
  ENNReal.ofReal (readIntensity η label / clockBase d m η)
def readMove (d m : ℕ) : ReadLabel d m → State d :=
  Sum.elim (fun j => triple (d + 2) j.val)
    (fun c => unit (d + 2) (contactSite (patches d m) c))
def hardyFactor (q : ℝ) : ℝ := (1 + 1 / ((1 - q) / (2 * q))) / (1 - q * (1 + (1 - q) / (2 * q)))
def tailRatio (T : ℝ) : ℝ := Real.exp (-1 / T)
def rateScale (T : ℝ) : ℝ := max 1 (4 * hardyFactor (tailRatio T))
def costSlope (T : ℝ) : ℝ := Real.log 15872 + 225 / (2 * T)
def readGap (d m : ℕ) (T η : ℝ) : ℝ≥0 := let L := 5 * (1 + d / m)
  let w := ENNReal.ofReal (η / clockBase d m η)
  (min 1 (((4 * ENNReal.ofReal (hardyFactor (tailRatio T))) * (15872 : ℝ≥0∞) ^ L)⁻¹ *
      (w * 2⁻¹ * ENNReal.ofReal (Real.exp (-(225 * L) / (2 * T)))))).toNNReal
def readExponent (u T a : ℝ) : ℝ := let Z t := ∑' n, boltzmann u t n
  let shell := 4 * T * (a + Real.log (Z (2 * T) / Z T))
  let atom A := A / (2 * T) + Real.log (Z T)
  2 * a + |atom shell| + |atom (2 * shell + 2)| + 1
def readElapsed (d m : ℕ) (u T η : ℝ) : ℝ := let γ := (2 * clockBase d m η) * (readGap d m T η : ℝ) / 2
  readExponent u T 1 * (d + 2 : ℕ) / (2 * γ)
def readTime (d m : ℕ) (u T η : ℝ) : ℝ≥0 := (readElapsed d m u T η).toNNReal
def paperRead (d m : ℕ) (u T η : ℝ) : Kernel (State d) :=
  heat (metropolis (gibbs u T) (signedProposal (readWeight η) (readMove d m)))
    (readClock d m η) (readTime d m u T η)
def logBudget (d : ℕ) : ℕ := ⌈(d : ℝ) / Real.log ((d : ℝ) + 2)⌉₊
def dryMark {d m : ℕ} : ReadLabel d m → Bool
  | .inl _ => false
  | .inr c => decide (2 ≤ contactSite (patches d m) c)
def extraAttempts (d m : ℕ) (η : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  let dryMass := ∑' mark : ReadLabel d m, if dryMark mark then readWeight η mark else 0
  ∑' n : ℕ, (poissonMeasure (readClock d m η * t)).toPMF n * ((n : ℝ≥0∞) * dryMass)
def charge {d : ℕ} (x : State d) : G d := Q (fun i => x i.succ.succ)
def launch {d : ℕ} (cmd : Fin d → Bool) (x : State d) : State d :=
  fun i => x i + if (Fin.cons false (Fin.cons false cmd) : Fin (d + 2) → Bool) i then 1 else 0
def counterTest {d : ℕ} (P : Kernel (State d)) :
    (K : ℕ) → State d → G d → ((Fin K → G d) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, f => f (fun i => i.elim0)
  | K + 1, x, J, f =>
    ∑' y, P x y *
      (let J' := J + (charge y - charge x)
       counterTest P K y J' (fun os => f (Fin.cons (-J') os)))
def streamExperiment {d : ℕ} (u T : ℝ) (holdTime : ℝ≥0)
    (P : Kernel (State d)) (K : ℕ) (cmd : Fin d → Bool)
    (f : (Fin K → G d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, gibbs u T x *
    (∑' h, oldHold u T holdTime (launch cmd x) h * counterTest P K h 0 f)
def SparseOperatingAt (K D : ℕ) (u T : ℝ) : Prop :=
  (0 < logBudget D ∧ logBudget D ≤ D ∧ (logBudget D : ℝ) < D / Real.log ((D : ℝ) + 2) + 1) ∧
  Fintype.card (Fin K → G D) = 2 ^ (K * D) ∧
  ∀ η p : ℝ, 0 < η → η ≤ 1 → ((D : ℝ) + 2) ^ (-p) ≤ η →
    K * readElapsed D (logBudget D) u T η ≤
      (K * readExponent u T 1 * rateScale T) * ((D : ℝ) + 2) ^ (p + 10 * costSlope T + 1)
def ClosedHoldAt (D : ℕ) (u T : ℝ) : Prop :=
  ∀ t : ℝ≥0, (∀ x : State D, ∑' y, oldHold u T t x y = 1) ∧
    (∀ y : State D, ∑' x, gibbs u T x * oldHold u T t x y = gibbs u T y) ∧
    ∀ x y : State D, oldHold u T t x y ≠ 0 → charge y = charge x
def ExtraAttemptsAt (K D : ℕ) (u T : ℝ) : Prop :=
  ∀ (_ : 0 < D) {η : ℝ}, 0 < η → η ≤ 1 →
    let m := logBudget D
    let τ := readTime D m u T η
    let s := extraSites D m
    s ≤ m ∧ (τ : ℝ) = readElapsed D m u T η ∧
      extraAttempts D m η (K * τ) = ENNReal.ofReal (2 * (s : ℝ) * η * K * (τ : ℝ))
end C200.P6Physical
/-! ## Held-origin and optimal commanded comparisons -/
noncomputable section
namespace C200.P6Ideal
open C200.RegistrySurface Finset
open scoped ENNReal
def address {d : ℕ} (b : Fin d → Bool) : G d := Q (fun i => if b i then 1 else 0)
def inverseApprox (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 1 + (1-a)*inverseApprox a n
def predecessor (d : ℕ) (z : G (d+1)) : G d :=
  (F d * inverseApprox (F (d+1)) d : ℤ) *
    ZMod.castHom (show 2^d ∣ 2^(d+1) by simp [pow_succ]) (G d) z
def lift (d : ℕ) (a : G d) (b : Bool) : G (d+1) := address (Fin.cons b (Function.invFun (@address d) a))
def pushMass {A B : Type*} [Fintype A] (p : A → ℝ) (f : A → B) (y : B) : ℝ := by
  classical
  exact ∑ x, if f x = y then p x else 0
def likelihood {A : Type*} {K : ℕ} (p : A → ℝ) (x : Fin K → A) : ℝ := ∏ j, p (x j)
def experiment (K d : ℕ) (p : G d → ℝ) (s : G d → (Fin K → G d) → ℝ) : ℝ :=
  (∑ θ, ∑ z : Fin K → G d, likelihood p z * s θ (fun i => θ-z i)) / Fintype.card (G d)
def loss {d : ℕ} (g h : G d) : ℝ := if g=h then 0 else 1
def liftTest (d : ℕ) (p : G (d+1) → ℝ) {K : ℕ} (a : G d) (y : Fin K → G (d+1)) : G (d+1) :=
  if likelihood (fun z => p (lift d a true-z)) y ≤ likelihood (fun z => p (lift d a false-z)) y
    then lift d a false else lift d a true
def originDecoder (K : ℕ) : (d : ℕ) → (G d → ℝ) → (Fin K → G d) → G d
  | 0, _, _ => 0
  | d+1, p, y => liftTest d p (originDecoder K d (pushMass p (predecessor d)) (predecessor d ∘ y)) y
def rho (w : ℤ → ℝ≥0∞) (K : ℕ) : ℝ :=
  sSup {x | ∃ t : (Fin K → ℤ) → ℝ≥0∞,
    (∀ v, t (v-1)+t v ≤ ∏ j, w (v j)) ∧ x=2*(∑' v, t v).toReal}
def originBase (u T : ℝ) : ℝ := (∑' n : ℤ, min (thermalSite u T n) (thermalSite u T (n+1))).toReal/2
def liftBase (u T : ℝ) : ℝ := (1+Real.sqrt (1-(integerCapacity (thermalSite u T))^2))/2
def FairOriginAt (D : ℕ) (u T : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0<ε → ε≤1/2 → ∀ K : ℕ,
    (∀ dec : (Fin K → G D) → G D → ℝ≥0∞, (∀ y, ∑ g, dec y g ≤ 1) →
      1-ε ≤ experiment K D (chargeMass (thermalSite u T) D) (fun g y => (dec y g).toReal) →
      Real.log ((D : ℝ)/(4*ε))/(-Real.log (originBase u T)) ≤ K) ∧
    (Real.log ((D : ℝ)/(2*ε))/(-Real.log (liftBase u T)) ≤ K →
      experiment K D (chargeMass (thermalSite u T) D)
        (fun g y => loss g (originDecoder K D (chargeMass (thermalSite u T) D) y)) ≤ ε)
def PrintedOriginBounds (D : ℕ) (u T : ℝ) : Prop := let p := thermalSite u T
  ∀ K : ℕ, ∀ dec : (Fin K → G D) → G D → ℝ≥0∞, (∀ y, ∑ g, dec y g ≤ 1) →
    experiment K D (chargeMass p D) (fun g y => (dec y g).toReal) ≤ (1-rho p K/2)^D ∧
    experiment K D (chargeMass p D) (fun g y => loss g (originDecoder K D (chargeMass p D) y)) ≤
      D*(Real.sqrt (1-(integerCapacity p)^2)^K/2)
def uncodedFair {d : ℕ} (w : ℤ → ℝ≥0∞) (dec : G d → G d → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞)^d)⁻¹ * ∑ g, ∑ z, integerCharge w d z * dec (g+z) g
def guessShift {d : ℕ} (z y g : G d) : ℝ≥0∞ := if y-z=g then 1 else 0
def parityPeak (w : ℤ → ℝ≥0∞) : ℝ≥0∞ := max (epush w (fun n => (n : ZMod 2)) 0) (epush w (fun n => (n : ZMod 2)) 1)
def PrintedCommandBounds (D : ℕ) (u T : ℝ) : Prop := let p := thermalSite u T
  ∃ z : G D, (∀ y, ∑ g, guessShift z y g=1) ∧
    uncodedFair p (guessShift z) = integerCharge p D z ∧ integerCharge p D z ≤ parityPeak p^D ∧
    ∀ dec : G D → G D → ℝ≥0∞, (∀ y, ∑ g, dec y g ≤ 1) → uncodedFair p dec ≤ integerCharge p D z
end C200.P6Ideal
/-! ## Metered operating contract -/
noncomputable section
namespace C200.P6.Public
open C200.RegistrySurface
open Routing
open scoped ENNReal NNReal
def MeteredChannelAt {L k w n q b : ℕ} (tab : ReadTable L k (2^w))
    (keep : Vector Bool (2*2^w)) (setupFee : ℕ) (cap : Polynomial ℕ)
    (u T target c : ℝ) (D : ℕ) : Prop :=
  n*L+b=D ∧ Nat.card (Fin q → Word w)=2^(w*q) ∧ target*D≤(w : ℝ)*q ∧ 0<w ∧
    (∀ msg : Fin q → Word w, ∀ raw : Fin (k+1) → List Bool,
      setupFee+(writeCommand (n:=n) (b:=b) tab keep msg).2+
        (readReports (n:=n) (m:=q) (b:=b) tab keep ((n-q)/2) raw).2 ≤ cap.eval D) ∧
    let enc := fun msg : Fin q → Word w => (writeCommand (n:=n) (b:=b) tab keep msg).1
    let dec := fun (os : Fin (k+1) → C200.RegistrySurface.G (n*L+b)) (j : Fin q) =>
      (readReports (n:=n) (m:=q) (b:=b) tab keep ((n-q)/2)
        (fun i => bitsOf (n*L+b) (os i).val)).1.get j
    ∀ msg : Fin q → Word w, ∀ m : ℕ, 0<m → m≤n*L+b → ∀ η : ℝ, 0<η → η≤1 →
      ∀ hold : ℝ≥0,
        C200.P6Physical.streamExperiment u T hold (C200.P6Physical.paperRead (n*L+b) m u T η)
          (k+1) (enc msg) (fun os => if dec os≠msg then 1 else 0) ≤
          ENNReal.ofReal (Real.exp (-(D : ℝ)))+ENNReal.ofReal (Real.exp (-c*D))+
            2*((k : ℝ≥0∞)+1)*ENNReal.ofReal (Real.exp (-((n*L+b+2 : ℕ) : ℝ)))
def OperatingAt (K D : ℕ) (u T : ℝ) : Prop :=
  C200.P6Physical.SparseOperatingAt K D u T ∧ C200.P6Ideal.FairOriginAt D u T ∧
    C200.P6Physical.ClosedHoldAt D u T ∧ C200.P6Physical.ExtraAttemptsAt K D u T
def additionalReports (C r : ℝ) : ℕ := ⌊Real.log (1/(C-r))/(-Real.log (Real.sqrt (1-C^2)))⌋₊
end C200.P6.Public

namespace C200.P6.Public
open C200.Protected.Tape C200.RegistrySurface Filter

/-- One generated and fully billed code at every sufficiently large depth. -/
def meteredStorageAndThreeTasksType {u T : ℝ} (U : Name u) (Temp : Name T) : Prop :=
  0 < T → ∀ {r : ℝ}, 0 < r → r < integerCapacity (thermalSite u T) →
    let k := additionalReports (integerCapacity (thermalSite u T)) r
    ∃ A : ℕ, ∃ ri ro : ℚ, 0 < ri ∧ 0 < ro ∧ ri < 1 ∧ ro < 1 ∧
      ∃ M prec num den : ℕ, 0 < M ∧ 0 < prec ∧ 0 < den ∧ ∃ c : ℝ, 0 < c ∧
        ∃ cap : Polynomial ℕ, ∀ᶠ D : ℕ in atTop,
          let L := Setup.blockLength M D
          let n := D/L
          let q := Setup.schedule ro n
          let code := Setup.setupPipeline U Temp k ri M prec num den A D
          MeteredChannelAt (n:=n) (q:=q) (b:=D%L) code.post.table code.post.flags
              code.fee cap u T r c D ∧
            OperatingAt (k+1) D u T ∧ P6Ideal.PrintedOriginBounds D u T ∧
              P6Ideal.PrintedCommandBounds D u T

theorem metered_storage_and_three_tasks {u T : ℝ} (U : Name u) (Temp : Name T) :
    meteredStorageAndThreeTasksType U Temp := by
  sorry
end C200.P6.Public
