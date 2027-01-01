import FastLDMI.Spoke.Visit

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

variable [DecidableEq K] {b : Bool}

def Left (D : Data V K) (H : Finset V) (s : State V K) (l : List V) :=
    ∀ i ∈ H, s.waits D i → i ∈ l

theorem Left.tail (v : Left D H s (i::l)) : Left D H (s.commit D i) l := by
  intro j m p
  have n : j ≠ i := by
    intro g;subst j;have h := p.1;rw [stamp_new] at h;omega
  exact (List.mem_cons.mp (v j m ⟨(stamp_old n).symm.trans p.1,p.2⟩)).resolve_left n

theorem saved (x : s.waits D i) :
    bank r (s.commit D i)+4500*(r.length+1) = bank r s := by
  rw [bank,bank,←cost_commit x]
  ring

theorem cycle_ok (d : Axis V) (w : s.Valid M) (e : Fan D H) (y : Paid D H s b)
    (u : ∀ j, j ∉ H → j ∈ r) (o : ∀ i ∈ l, i ∈ H) (v : Left D H s l) :
    Good M H r s (room d r l b) (cycle d D r l s b) := by
  induction l generalizing s b with
  | nil => exact base_ok w (fun i m p => List.not_mem_nil (v i m p)) d _
  | cons i l ih =>
    have m := o i (.head _)
    have f : ∀ j ∈ l, j ∈ H := fun _ n => o _ (.tail _ n)
    by_cases p : s.waits D i
    · have k := collision_ok w e m u
      cases z : collision D s i r with
      | none =>
        rw [z] at k
        obtain ⟨h,t⟩ := pass (l := l) d p z (confirm_eq d e m y u)
        have g := ih (w.commit p k) (y.next w e m) f v.tail
        refine ⟨h.symm ▸ g.valid,?_,?_⟩
        · have j := g.better
          unfold improves at *
          rwa [h,←commit_same (s := s) (D := D) m]
        rw [h]
        have a := g.time
        have b := saved (r := r) p
        simp only [room,List.length_cons,paidNow] at t a ⊢
        omega
      | some a =>
        rw [z] at k
        obtain ⟨h,t⟩ := hit (l := l) (b := b) d p z
        refine ⟨h.symm ▸ (w.resolve p.2 k).1,Or.inl (h.symm ▸ resolve_smaller w p.2 k),?_⟩
        rw [h]
        have := bank_down (r := r) (.resolve i a p k) w
        unfold room;omega
    obtain ⟨h,t⟩ := skip (l := l) (b := b) (r := r) d p
    have g := ih w y f (fun j n k =>
      (List.mem_cons.mp (v j n k)).resolve_left (fun h => p (h ▸ k)))
    refine ⟨by rw [h];exact g.valid,by rw [h];exact g.better,?_⟩
    rw [h]
    have := g.time
    simp only [room,List.length_cons] at this ⊢
    omega


end
end FastLDMI.Spoke
