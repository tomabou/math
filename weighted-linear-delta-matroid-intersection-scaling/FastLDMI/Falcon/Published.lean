import FastLDMI.Falcon.Bounds

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
open Pulse
variable {C : Context U V K} {X : Site V K}
    {β b₀ n₀ : ℕ} {D : Axis V} {j₀ : Carries C X L T c N b₀ n₀}
    {unpack : Finset V → Pulse (Finset U)}
variable {r₀ : Ready w₀ D C T S h L unpack pick β c N b₀}
    {t₀ : Labels k L.entries (k::A) tag} {align : (special L.entries).map tag = A}


include g₀ t₀ j₀ align r₀

theorem thin : A.length ≤ c*b₀ := by
  rw [← align,List.length_map];exact j₀.thin

theorem narrow : A.length+1 ≤ w₀.len := by
  rw [w₀.length_eq]
  have m := (List.toFinset_card_of_nodup t₀.short).symm.trans_le (card_le_univ _)
  exact m

theorem awake :
    Fast L (dispatch C T (k::A) 0) (10+62*(A.length+1)+c*b₀) :=
  dispatch_ok (j₀:=j₀) (g₀:=g₀) (τ:=t₀) r₀.frame

include w
theorem release :
    let m := (finish w₀ D k p S f h q a C T unpack A (L.entries.map tag)).val
    m.special = k::A ∧ Published k p h S f q a L tag pick m (fee β) := by
  have fast := awake (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align)
  have b := thin (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align)
  obtain ⟨i,u⟩ := Budget.limit (v:=r₀.room) b
  simp only [finish,bind_val,ref_val,Pulse.cons,show (tab D fun _ => ref (0:K)).val = 0 from rfl]
  refine ⟨trivial,⟨?_,i,paint_ok (τ:=t₀) (align:=align) (g₀:=g₀) (fast:=fast) w₀ a,
    ranks_val _ _,?_,?_,fun x => (evaluate_ok (τ:=t₀) (align:=align) (fast:=fast) p f x).mono u⟩⟩
  · have := r₀.room.fee;unfold fee;omega
  · rw [j₀.rods]
    exact Jet.issue_ok.1
  intro e m
  refine (recover_ok (b:=t₀) (o:=j₀.matching) w₀ unpack r₀.read m).mono ?_
  rw [← w₀.length_eq]
  exact Budget.lookup (v:=r₀.room)

end
end FastLDMI.Falcon
