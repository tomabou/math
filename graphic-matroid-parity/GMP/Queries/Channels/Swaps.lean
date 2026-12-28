import GMP.Queries.Channels.Unbroken
import GMP.Tour.Setup
import GMP.Tour.Edits

/-!
# Thresholds for the symmetric difference of two bases

An edge that leaves and reenters the basis may cease to be
relevant. Its old scan was already charged. Retaining the cut
is safe as well.
-/

namespace GMP.Queries.Channels

open Anchor (Cuts Item)
open Keys (Bit)
open GMP.Tour

def swapped (C V E : ℕ) (a : ℕ → ℕ) (s t : ℕ → Bool) : Cuts :=
  fun c q => c < C ∧ ∃ e < E, s e ≠ t e ∧ ∃ b : Bool, q = a (arc V e b)+1

variable {C V E c n m : ℕ} {s t t' : ℕ → Bool} {a b rot : ℕ → ℕ}
  {ids : Array ℕ} {G : Instance (Fin n) (Fin m)}

theorem no_swaps (c q : ℕ) : ¬ swapped C V E a s s c q := by
  simp [swapped]

theorem newly_swapped (ed : Edits E t t' ids) {q : ℕ} (h : swapped C V E a s t' c q) :
    swapped C V E a s t c q ∨
      c < C ∧ ∃ i < ids.size, ∃ b, q = a (arc V (edited ids i) b)+1 := by
  obtain ⟨hc,e,he,diff,k,rfl⟩ := h
  by_cases f : s e = t e
  · rw [f] at diff
    obtain ⟨i,hi,m⟩ := (ed.flips e he).mp diff
    exact .inr ⟨hc,i,hi,k,by rw [edited,m,Nat.add_sub_cancel]⟩
  · exact .inl ⟨hc,e,he,f,k,rfl⟩

theorem changed (lt : c < C) (x : ℕ) (hx : x < V+2*E)
    (ne : (rot ∘ partner V t) x ≠ (rot ∘ partner V s) x) :
    swapped C V E a s t c (a x+1) := by
  rcases token_cases hx with l|⟨e,he,d,rfl⟩
  · simp [partner_vertex _ l] at ne
  refine ⟨lt,e,he,?_,d,rfl⟩
  intro h
  simp [partner_arc,h] at ne

theorem swaps_lift {R : Type} {P : Item R → Prop} {r : R → Bit}
    {ts : R → List ℕ} {qs : List ℕ}
    (old : Realizes G s rot a) (now : Realizes G t rot b) (lt : c < C)
    (valid : ∀ i, P (c,i) → ∀ x ∈ ts i, x < room n m)
    (good : ∀ x ∈ qs, x < room n m)
    (eq : ∀ i, P (c,i) → r i = contacts ((ts i).map b) (qs.map b)) :
    Lift (swapped C (n+1) (2*m+n) a s t) c (room n m)
      (fun i => (ts i).map a) (qs.map a) P r := by
  obtain ⟨inv,k⟩ := old.ordered.order
  have inject := permutation k.perm now.ordered.inj
  have cont := continuous old.ordered now.ordered k.perm (changed lt)
  have same {u : List ℕ} (h : ∀ x ∈ u, x < room n m) :
      (u.map a).map (b ∘ inv) = u.map b := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => by simp [k.perm.left _ (h _ hx)])
  apply by_motion inject cont
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact old.ordered.bound (good _ hx)
  · intro i active
    rw [same (valid i active),same good,eq i active]

end GMP.Queries.Channels
