import FastLDMI.Window.Spool.Stop

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session Arms.Dag
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
open Foil

def fill {U : Type} (v : Axis V) (f : V → MM.Result U) :=
  let x := Pulse.tab v fun i => Pulse.invoke (f i)
  (⟨x.val,x.time+steps [.read,.read,.write]⟩ : MM.Result (V → U))

omit [DecidableEq V] [Fintype V] in
theorem fill_ok {U : Type} (v : Axis V) (s : V → Result U)
    (y : V → U) (u : ∀ i, (s i).value = y i) (t : ∀ i, (s i).cost ≤ n) :
    (fill v s).value = y ∧ (fill v s).cost ≤ 7+v.len*(n+5) := by
  have p := Pulse.tab_le v (p:=fun i => Pulse.invoke (s i)) (n:=1+n)
    (fun i => Nat.add_le_add_left (t i) _)
  rw [show 1+n+4 = n+5 by omega] at p
  exact ⟨funext u,by simp only [fill,steps,List.length_cons,List.length_nil];omega⟩

def group (v : Axis V) (m : V → V) (h : V) :=
  Crown.mask v fun i => ⟨decide (m i = h),steps [.read,.read,.read,.read,.jump,.write]⟩

theorem group_ok (v : Axis V) (a : ∀ i, i ∈ C ↔ m i = h) :
    (group v m h).value = C ∧ (group v m h).cost ≤ 7+v.len*11 :=
  Crown.mask_ok v _ (n:=6) (by simp [a]) (fun _ => le_rfl)

def clip (v : Axis V) (C : Finset V) (f : V → K) :=
  fill v fun i => ⟨if i ∈ C then f i else 0,
    steps [.read,.read,.read,.jump,.read,.read,.read,.write]⟩

theorem clip_ok (v : Axis V) (C : Finset V) (f : V → K) :
    (clip v C f).value = strip C f ∧ (clip v C f).cost ≤ 7+v.len*13 :=
  fill_ok v _ _ (n:=8) (fun _ => rfl) (fun _ => le_rfl)

def shear (v : Axis V) (c : Bool) (C : Finset V) (h : V) (f : V → K) :=
  let a := fill v fun i => ⟨(Foil.slot c C h f).row i,
    steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.add,.write]⟩
  (⟨⟨h,C,a.value,c⟩,a.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .write,.write,.write,.write,.write]⟩ : Result (Slot V K))

theorem shear_ok (v : Axis V) (c : Bool) (C : Finset V) (h : V) (f : V → K) :
    (shear v c C h f).value = Foil.slot c C h f ∧ (shear v c C h f).cost ≤ 19+v.len*16 := by
  unfold shear
  generalize_proofs
  exact ⟨rfl,by
    have z := Pulse.tab_le v (p:=fun i =>
      Pulse.invoke (⟨(Foil.slot c C h f).row i,steps [.read,.read,.read,.jump,.read,.read,
        .jump,.read,.read,.add,.write]⟩ : Result K)) (n:=12) (fun _ => le_rfl)
    simp only [fill,steps,List.length_cons,List.length_nil] at z ⊢; omega⟩

end Spool

end
end FastLDMI.Gliding
