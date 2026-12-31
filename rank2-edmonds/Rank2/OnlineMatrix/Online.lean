import Rank2.OnlineMatrix.Payment

/-! Two online interpreters. Label construction uses the executable
listings. Neither the mathematical cardinality nor a set-to-list choice
is used by the interpreters. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open UniformMM
variable {I J T K : Type} [Field K] [DecidableEq K]
    [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
    (B : Config) (n : ℕ)

def onMul (f : K → ℕ) (x : Storage (MM.Args I J T) K) :
    Run (Storage (Mat I J) K) :=
  let i := Names.index I
  let j := Names.index J
  let k := Names.index T
  let a := pack i.val k.val x.1
  let b := pack k.val j.val x.2
  let t := B.run n f a.val b.val
  let r := unpack i.val j.val t.val
  ⟨r.val,i.work+j.work+k.work+(a.work+b.work+r.work)+t.work+512,t.peak⟩

def onGauss (f : K → ℕ) (x : Storage (Mat I J) K) :
    Run (Storage (Elim.Answer I J) K) :=
  let i := Names.index I
  let j := Names.index J
  let a := pack i.val j.val x
  let t := UniformElim.run B n f a.val
  let r := unpack j.val i.val t.val.2
  ⟨(t.val.1,r.val),i.work+j.work+(a.work+r.work)+t.work+512,t.peak⟩

theorem same_mul (f g : K → ℕ) (x : Storage (MM.Args I J T) K) :
    Same (onMul B n f x) (onMul B n g x) := by
  simp only [Same,onMul,(run_same B n _ _ f g).1,(run_same B n _ _ f g).2,and_self]

theorem same_gauss (f g : K → ℕ) (x : Storage (Mat I J) K) :
    Same (onGauss B n f x) (onGauss B n g x) := by
  simp only [Same,onGauss,(UniformElim.run_same B n _ f g).1,
    (UniformElim.run_same B n _ f g).2,and_self]

variable [Fintype I] [Fintype J] [Fintype T]

noncomputable def product (I J T : Type) [Address I] [Address J] [Address T]
    [Fintype I] [Fintype J] [Fintype T] : MM.Product I J T :=
  let u := Names.fixed I
  let v := Names.fixed J
  let z := Names.fixed T
  matmul u v z (B.build n u.n v.n z.n)

noncomputable def inverse (I J : Type) [Address I] [Address J]
    [Fintype I] [Fintype J] : Elim.Solve I J :=
  let u := Names.fixed I
  let v := Names.fixed J
  solve u v (UniformElim.build B n u.n v.n)

end Rank2.Online.Ordinal

