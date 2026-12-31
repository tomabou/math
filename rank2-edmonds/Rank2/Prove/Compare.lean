import Rank2.Online.Address
import Rank2.Internal.DeltaStored
import Rank2.Prove.Transport
/-! Each new equation is tested on the original left matrix.
No test is repeated once it has passed on all rows. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}

namespace Verify
open Internal.Frag
variable [DecidableEq K] [Fintype I]


abbrev Left (m : ℕ) (I : Type) := Both (Mat I (Line m)) (Flat.Weights m)

def compareEntry (u : Cover m) (x : I × T) : Code (Left m I) Flag :=
  match u.recs x.2 with
  | none => .flag false
  | some o => Frag.opposite (.isZero (.sub (.get .fst x.1 o.ends.l)
      (.mul (.atIdx .snd x.2) (.get .fst x.1 o.ends.r))))

def broken (A : Matrix I T K) (l : Log m K) (x : I × T) :=
  ∃ o, l.recs x.2 = some o ∧ ¬ (o.ends.eqn (l.raw x.2)).Holds (A.row x.1)

def size (u u' : Cover m) := (u'.stored \ u.stored).card
def entries (u u' : Cover m) (I : Type) [Fintype I] := (univ (α:=I) ×ˢ (u'.stored \ u.stored)).toList
def region (u : Cover m) (e : T) : Area m :=
  match u.recs e with
  | none => ∅
  | some o => o.origin.past

def compareAll (u u' : Cover m) (I : Type) [Fintype I] [Online.Address I] :
    Large.Flow (Left m I) (Left m I) (Option (I × T)) :=
  (Delta.fresh u u').bind fun l =>
    Large.Flow.seek (compareEntry u') ((Online.ordered Finset.univ).product l)

theorem compare_ok (ha : Small g h A) (hu : ∀ i, height g (l.raw i) ≤ h) (x : I × T) :
    Large.Tests (compareEntry l.page x) (height g) (A,l.raw) (broken A l x)
      64 (Lens.endH h) := by
  have hl : Low g h (Left m I) (A,l.raw) := ⟨ha,hu⟩
  have hv := Cost.static (A:=Left m I) (x:=(A,l.raw)) (compareEntry l.page x) hl
  have hb : cap (compareEntry l.page x) ≤ 64 := by
    unfold compareEntry
    split <;> simp [Internal.cap,Frag.opposite,Code.get,atIdx,Code.sub,Code.mul]
  refine ⟨_,?_,hv.run.weaken hb (Nat.mul_le_mul_right _ hb)⟩
  unfold compareEntry broken
  change _ ↔ ∃ o, l.page.recs x.2 = some o ∧ _
  split
  next he => simp [he]
  next o he =>
    rw [val_opposite]
    simp [he,sub_eq_zero,Ends.eqn,Eqn.Holds]

omit [DecidableEq K] [Fintype I] in
theorem all_ok (hl : Clean g h B D l) (hl' : Clean g h' B D l') (hd : Dropped l l')
    (ha : ∀ i, l.flat.In (A.row i))
    (hc : ∀ i e, e ∈ l'.page.stored \ l.page.stored → ¬ broken A l' (i,e)) :
    ∀ i, l'.flat.In (A.row i) := by
  intro i
  apply (hl'.sound.rep _).mpr
  intro e o he
  cases hs : l.recs e with
  | none =>
    have hx : e ∈ l'.page.stored \ l.page.stored := by simp [Book.page,he,hs]
    exact by_contra fun hh => hc i e hx ⟨o,he,hh⟩
  | some r =>
    obtain ⟨ho,hy⟩ := hd.prior _ _ hs
    obtain rfl := Option.some.inj (he.symm.trans ho)
    rw [hy]
    exact (hl.sound.rep _).mp (ha i) _ _ hs

end Verify
end Rank2.Local
