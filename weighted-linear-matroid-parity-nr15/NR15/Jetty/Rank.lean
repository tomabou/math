import NR15.Tier.YePicker
import NR15.Root.HiSheltered
import NR15.Tier.WnLive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jetty

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
open NR15.Root.High NR15.Root.High.Logbook NR15.Cedar NR15.Vote NR15.Radius
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o j t a r : ℕ}
  {f g : Replace.Packet F} {i x : Fin n} {e : Fin m ↪ Fin n}
  {R : ℕ → ℕ → Prop} {color : Fin n → Bool} {μ : Fin n → Prop}
  {G : Matrix (Fin n) (Fin n) F}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 700000

def rangeAt (f : Replace.Packet F) (i : Fin n) (k : ℕ) :=
  (range k).filter fun a => i ∈ Old.area n f a

theorem card (f : Replace.Packet F) (i : Fin n) (k : ℕ) :
    (rangeAt f i k).card = Logbook.count f i k := by
  induction k with
  | zero => simp [rangeAt, Logbook.count, code]
  | succ k ih =>
    unfold rangeAt at *
    by_cases h : i ∈ Old.area n f k
    · rw [Logbook.succ h, Finset.range_add_one, filter_insert, if_pos h, card_insert_of_notMem, ih]
      simp
    rw [Logbook.equal h, Finset.range_add_one, filter_insert, if_neg h, ih]

theorem ranked (q : Braid (Old.area n f) (Old.area m g) a t e R)
    (u : ∀ ⦃a b c⦄, R a b → R a c → b = c)
    (w : ∀ ⦃a b c⦄, R a c → R b c → a = b) (d : R k l)
    {y : Fin m} (h : y ∈ Q l) :
    Logbook.count f (e y) k = Logbook.count g y l := by
  rw [← card, ← card]
  have step : ∀ b ∈ rangeAt f (e y) k, ∃ c ∈ rangeAt g y l, R b c := by
    intro b v
    obtain ⟨p,z⟩ := mem_filter.mp v
    obtain ⟨c,p',z'⟩ := q.lower d y h b (mem_range.mp p) z
    exact ⟨c,mem_filter.mpr ⟨mem_range.mpr p',(q.mem z').mp z⟩,z'⟩
  choose φ hf hr using step
  apply Finset.card_bij φ hf
  · intro b v c s r
    exact w (hr b v) (r.symm ▸ hr c s)
  · intro b v
    obtain ⟨p,z⟩ := mem_filter.mp v
    obtain ⟨c,p',z'⟩ := q.other d y h b (mem_range.mp p) z
    exact ⟨c,mem_filter.mpr ⟨mem_range.mpr p',(q.mem z').mpr z⟩,u (hr _ _) z'⟩


end NR15.Jetty
