import Rank2.OnlineExtension.Tower
import Rank2.OnlineTower.Seed
import Rank2.UniformDense.Fill

/-! Explicit arrays at one level. The alphabet is truncated before
allocation. The three dense input blocks are copied once, so later
access has no stack of deferred embedding operations. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

open QuadraticAlgebra
namespace Seed
variable (s : Seed K p)

def digit (z : Vector K q) (i : Fin (min d (q*q))) : Up s :=
  let j : Fin (q*q) := i.castLE (min_le_right _ _)
  let pair := finProdFinEquiv.symm j
  ⟨z.get pair.1,z.get pair.2⟩

theorem digit_inj (d : ℕ) (z : Vector K q) (hz : Function.Injective z.get) :
    Function.Injective (s.digit (d:=d) z) := by
  intro i j hij
  have h₁ := hz (congrArg re hij)
  have h₂ := hz (congrArg im hij)
  exact Fin.ext (congrArg (@Fin.val (q*q)) (finProdFinEquiv.symm.injective (Prod.ext h₁ h₂)))

def alphabet (d : ℕ) (z : Vector K q) : Run (Vector (Up s) (min d (q*q))) :=
  fill (fun i => .step (s.digit z i) 24)

theorem alphabet_ok (d : ℕ) (z : Vector K q) (hz : Function.Injective z.get) :
    Post (s.alphabet d z) (37*d+9) 0 (fun a => Function.Injective a.get) := by
  have hu : Post (s.alphabet d z) (fillW (min d (q*q)) 24) 0
      (fun a => ∀ i, a.get i = s.digit z i) :=
    fill_ok (P:=fun i x => x = s.digit z i) (fun i => ⟨rfl,le_rfl,le_rfl⟩)
  refine ⟨?_,hu.work.trans ?_,hu.peak⟩
  · intro i j hij
    apply s.digit_inj d z hz
    exact (hu.val i).symm.trans (hij.trans (hu.val j))
  · unfold fillW
    omega

def vectorIndex (m : ℕ) : Line m × Line m ≃ Fin ((m*2)*(m*2)) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

def promote (X : Line m → Line m → K) : Run (Line m → Line m → Up s) :=
  let a := fill (fun i =>
    let t := (vectorIndex m).symm i
    .step (⟨X t.1 t.2,0⟩ : Up s) 48)
  ⟨fun i j => a.val.get (vectorIndex m (i,j)),a.work+8,a.peak⟩

theorem promote_ok (X : Line m → Line m → K) :
    Post (s.promote X) (244*m^2+17) 0
      (fun Y => Y = fun i j => algebraMap K (Up s) (X i j)) := by
  let f := fun i =>
    let t := (vectorIndex m).symm i
    (⟨X t.1 t.2,0⟩ : Up s)
  have h := fill_ok (P:=fun i x => x = f i) (w:=48) (b:=0)
    (f:=fun i => .step (f i) 48) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine ⟨?_,?_,h.peak⟩
  · funext i j
    exact (h.val (vectorIndex m (i,j))).trans (by
      simp only [f,Equiv.symm_apply_apply]
      rfl)
  · apply (Nat.add_le_add_right h.work 8).trans
    unfold fillW
    exact le_of_eq (by ring)

def transfer (x : Buf m K) : Run (Buf m (Up s)) :=
  let a := s.promote x.1
  let b := s.promote x.2.1
  let c := s.promote x.2.2
  ⟨(a.val,b.val,c.val),a.work+b.work+c.work+32,max a.peak (max b.peak c.peak)⟩

theorem transfer_ok (B : Basic m K) :
    Post (s.transfer B.buf) (732*m^2+83) 0
      (fun Y => Y = (B.map (algebraMap K (Up s))).buf) := by
  have a := s.promote_ok B.D
  have b := s.promote_ok B.E
  have c := s.promote_ok B.Z
  refine ⟨Prod.ext a.val (Prod.ext b.val c.val),?_,max_le a.peak (max_le b.peak c.peak)⟩
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a.work b.work) c.work) 32).trans
  omega

end Seed
end Rank2.OnlineTower
