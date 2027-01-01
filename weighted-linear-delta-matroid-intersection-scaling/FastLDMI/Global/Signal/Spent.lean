import FastLDMI.Global.Signal.Bill

/-! # The side budget telescopes with the actual number of touched axes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}

open Finder.Pressure Finder.Shadow Delivery Finder.Inventory
variable {income β γ : ℕ} {Z : Wave W} {τ : Test W} {d : U → W} {raw : W → V}
    {m : Heavy.Machine U K} {p : U} {v : V} {y : U}


open scoped Classical

def used (D : Finset V) (C : V → Prop) := (D.filter C).card

def paid (D : Finset V) (C : V → Prop) (m : V → V) (h : V) :=
  used D C - used D (region C m h)

theorem used_zero (n : ¬ ∃ j ∈ D, C j) : used D C = 0 :=
  card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j p => n ⟨j,mem_filter.mp p⟩)

theorem plus (D : Finset V) (C : V → Prop) (m : V → V) (h : V) :
    paid D C m h + used D (region C m h) = used D C := by
  unfold paid
  exact Nat.sub_add_cancel (card_le_card fun _ a => mem_filter.mpr
    ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.1⟩)

theorem spent (w : Traced P C x L X D e J) (b : s.Allowed J) (v : Frame X x e s)
    (t : Span C e) (h : V) :
    J.card-1 ≤ paid D C x.m h := by
  let F := (D.filter C).filter (fun v => x.m v ≠ h)
  have k : Set.InjOn (x.m ∘ e) J := by
    intro i a j b' t'
    have z := (Port.distinct_iff.mp b.2).1 a b'
    exact z (t.inj ((v.hub _).trans (t'.trans (v.hub _).symm)))
  have m : J.image (x.m ∘ e) ⊆ insert h (F.image x.m) := by
    intro j u
    obtain ⟨y,r,rfl⟩ := mem_image.mp u
    obtain ⟨a,b,c,d'⟩ := w.touched y r
    by_cases p : x.m (e y) = h
    · exact mem_insert.mpr (.inl p)
    exact mem_insert.mpr (.inr (mem_image.mpr
      ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨b,c⟩,d'.trans_ne p⟩,d'⟩))
  have t₁ := (card_le_card m).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
  rw [card_image_iff.mpr k] at t₁
  have t₂ : used D (region C x.m h) + F.card = used D C := by
    unfold F used region
    convert card_filter_add_card_filter_not (s := D.filter C) (fun v => x.m v = h) using 3 <;>
      ext <;> simp [and_assoc]
  unfold paid; omega

end
end FastLDMI.Global.Signal
