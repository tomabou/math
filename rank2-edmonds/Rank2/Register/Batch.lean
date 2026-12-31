import Rank2.Register.Step

/-! Process an entire pass using a snapshot of the old handles.
Depth increases by one for the whole batch, not once per equation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
open Internal (Mid Cost Low)
variable {g : Gauge K} {N : ℕ} {B : Mid m K} {D : EntryTable m 2 K} {I J : Type}
    {R : Matrix (Line m) J K} {t : Handle m} {a a' a'' : Shelf m k}
    {Y : Archive k} {u : Fin d → K}
variable {l l' l'' : Log m K} {v : Shelf.Cache k N K}
    {f : Square.Routine d (slots k) 2} {L : ℕ[X]} {D₀ ε r₀ : ℝ}
open Code
variable [DecidableEq K] {o : Wish m} {q : List (Wish m)}

def batch (N : ℕ) (f : Square.Routine d (slots k) 2) :
    List (Wish m) → Tag m k → Flow (Source d m k N) (Label d m k N)
  | [],l => Flow.label l
  | x::xs,l => (register N f l.1 x l.2).bind (batch N f xs)

structure Prepared (g : Gauge K) (h b : ℕ) (u : Fin d → K) (B : Mid m K) (D : EntryTable m 2 K)
    (a : Shelf m k) (v : Shelf.Cache k N K) (n : ℕ) (l : Log m K) : Prop where
  valid : a.Valid
  sync : Shelf.Synced g h B D a v
  alphabet : Stage.Alphabet g h u
  two : 2 ≤ h
  core : Small g h B
  right : Small g h D
  ledger : Ledger g b B D a n l

theorem batch_ok (hf : Square.Certified f D₀ ε L)
    (ha : Prepared g h b u B D a v (n+1) l) (hL : L.eval (h+d+slots k) ≤ b)
    (hq : ∀ o ∈ q, o.Legal a n) (hn : n ≤ k^2+1) (hc : a.size + q.length ≤ N+1) :
    Pays g (batch N f q (a,l.page)) (load u B D v l)
      (Applied g h b u B D a l n q D₀ ε) (priceH m h b) := by
  induction q generalizing a v l with
  | nil =>
    rw [batch]
    exact Pays.label (I:=Tag m k) ⟨v,l,rfl,rfl,ha.sync,
      ha.valid,ha.ledger,Shelf.Grows.refl _,rfl,Dropped.refl _,
      by simp [Promise],by simp⟩
  | cons o q ih =>
    rw [batch]
    rw [List.length_cons] at hc
    have he := register_ok hf ha.valid ha.sync ha.alphabet ha.two ha.core ha.right
      ha.ledger hL (hq _ List.mem_cons_self) hn (by omega)
    apply he.bind_same
    rintro ⟨a',e⟩ y w ⟨v',l',rfl,he',hs,hf'⟩
    dsimp only at he' hf' hs
    subst e
    have hh : Prepared g h b u B D a' v' (n+1) l' :=
      ⟨hf'.valid,hs,ha.alphabet,ha.two,ha.core,ha.right,hf'.ledger⟩
    have hu : ∀ i ∈ q, i.Legal a' n := by
      intro i hi
      have : i.Legal a n := hq _ (List.mem_cons_of_mem _ hi)
      exact ⟨hf'.grows.keep this.1,this.2⟩
    have hk : a'.size+q.length ≤ N+1 := by
      rw [hf'.size,List.length_singleton]; omega
    apply (ih hh hu hk).change
    rintro z y c ⟨v'',l'',rfl,hz,hS,ht⟩
    exact ⟨_,_,rfl,hz,hS,hf'.compose ht⟩

end Rank2.Local.History
