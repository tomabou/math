import FastLDMI.Amber.Travel

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Amber
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}


def height (r : List (Event V K)) := (r.map Event.len).sum

@[simp] theorem height_cons (o : Event V K) (r : List (Event V K)) :
    height (o::r) = o.len + height r := rfl

theorem Frame.keep (w : Frame M R P Q D E C h q L l f x B) (g : i ∈ sons C x.m) :
    Keep (part C x.m i) C (Balance.old x i) x := (Balance.before w.branch.low).holds i g

theorem Frame.row (w : Frame M R P Q D E C h q L l f x B) :
    Tier.ShortRow (inside C) h l f x.q := by
  cases w.scope.clipped with
  | fork _ u _ => exact u (Nat.lt_succ_of_le (card_le_univ _))
  | held _ e _ => cases e

namespace Road
variable (w₀ : Road M R P Q D E C h q L τ r I t)
include w₀

theorem deep (g : j ∈ I) :
    (r.length:ℤ) ≤ height r ∧ height r ≤ Meter.above M C (Small.tree h q τ) j := by
  induction w₀ with
  | @stop C h q L l f x B w _ =>
    have z := w.branch.positive
    have : 0 ≤ Meter.above M C x j := Meter.rank_nonneg .. 
    have e := Balance.reaches w.branch w.big.size g
    change (([stamp C h l f x.toBed].length:ℤ) ≤ _) ∧
      _ ≤ Meter.above M C (Rise.crown h q l f x) j
    rw [e]
    simp only [List.length_singleton,Nat.cast_one,height,List.map_singleton,
      List.sum_singleton,stamp]
    omega
  | @down C h q L l f x B i r I t w p ih =>
    specialize ih g
    have e := p.last.2 g
    have k := w.keep (p.base.big.member w.branch.low rfl)
    have a := Balance.reaches w.branch w.big.size (Small.smaller _ _ _ e)
    have z := w.branch.positive
    change (((stamp C h l f x.toBed :: r).length:ℤ) ≤ _) ∧ _ ≤ Meter.above M C (Rise.crown h q l f x) j
    have c : height r ≤ Meter.above M C x j :=
      ih.2.trans_eq (Balance.same k (Small.smaller ..) e M 0).1
    rw [a,List.length_cons,Nat.cast_add,Nat.cast_one,height_cons]
    change (r.length:ℤ) + 1 ≤ l + height r ∧ l + height r ≤ Meter.above M C x j + l
    omega

theorem ceiling : height r ≤ ↑(R*M : ℕ) := by
  obtain ⟨j,g⟩ := w₀.last.1.hit
  have b := (mem_inter.mp g).1
  exact (w₀.deep b).2.trans (w₀.base.cap j (w₀.last.2 b))

theorem span : r.length ≤ R*M := by
  obtain ⟨j,g⟩ := w₀.last.1.hit
  exact_mod_cast (w₀.deep (mem_inter.mp g).1).1.trans w₀.ceiling

theorem reach : Reach E C q r := by
  induction w₀ with
  | stop w _ => exact extend_stack w.branch w.sub w.row (Tower.empty _ _ _)
  | down w _ ih =>
    apply extend_stack w.branch w.sub w.row
    exact fun q l p => ih q l (fun i g => p i (Small.smaller _ _ _ g))

end Road


end
end FastLDMI.Amber
