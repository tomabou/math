import GMP.Tour.Wiring
import GMP.Tour.Swaps

/-!
# Two permanent endpoint tokens per edge

The first V tokens belong to the vertices. The next two belong to
edge zero and so on. An active edge interchanges its two tokens,
while an inactive edge leaves both tokens at their own endpoints.
-/

namespace GMP.Tour

def arc (V e : ℕ) (b : Bool) := V+2*e+b.toNat

def partner (V : ℕ) (onTree : ℕ → Bool) (t : ℕ) :=
  if t < V then t else
  if onTree ((t-V)/2) then V+twin (t-V) else t

def Cut (V E : ℕ) (home : ℕ → ℕ) (onTree : ℕ → Bool) (e : ℕ) (S : ℕ → Prop) :=
  ∀ j < E, onTree j = true →
    ((¬ (S (home (arc V j false)) ↔ S (home (arc V j true)))) ↔ j = e)

structure Spanning (V E : ℕ) (home : ℕ → ℕ) (onTree : ℕ → Bool) : Prop where
  positive : 0 < V
  vertices : ∀ v < V, home v = v
  incidence : ∀ j < E, ∀ b, home (arc V j b) < V
  separate : ∀ e < E, onTree e = true → ∃ S, Cut V E home onTree e S
  connected : ∀ P : ℕ → Prop, (∀ e < E, onTree e = true →
      (P (home (arc V e false)) ↔ P (home (arc V e true)))) →
    ∀ u < V, ∀ v < V, P u → P v

variable {V E e j t : ℕ} {b d : Bool} {home : ℕ → ℕ} {onTree : ℕ → Bool}

theorem arc_lt (V : ℕ) (he : e < E) (b : Bool) : arc V e b < V+2*E := by
  cases b <;> simp [arc] <;> omega

theorem arc_le (V e : ℕ) (b : Bool) : V ≤ arc V e b := by unfold arc; omega

theorem arc_inj : arc V e b = arc V j d ↔ e = j ∧ b = d := by
  cases b <;> cases d <;> simp [arc] <;> omega

theorem token_cases (ht : t < V+2*E) : t < V ∨ ∃ e < E, ∃ b, t = arc V e b := by
  by_cases lt : t < V
  · exact .inl lt
  refine .inr ⟨(t-V)/2,by omega,?_⟩
  rcases show (t-V)%2 = 0 ∨ (t-V)%2 = 1 by omega with even|odd
  · exact ⟨false,by simp [arc]; omega⟩
  exact ⟨true,by simp [arc]; omega⟩

theorem partner_vertex (onTree : ℕ → Bool) (ht : t < V) : partner V onTree t = t :=
  ite_eq_left ht

theorem partner_arc (V : ℕ) (onTree : ℕ → Bool) (e : ℕ) (b : Bool) :
    partner V onTree (arc V e b) = arc V e (if onTree e then !b else b) := by
  have div : (arc V e b-V)/2 = e := by cases b <;> simp [arc]; omega
  rw [partner,ite_eq_right (not_lt_of_ge (arc_le _ _ _)),div]
  cases h : onTree e
  · rfl
  cases b
  · rw [ite_eq_left rfl,show arc V e false-V = 2*e by simp [arc]]
    simp [twin,arc,Nat.add_assoc]
  · rw [ite_eq_left rfl,show arc V e true-V = 2*e+1 by simp [arc]; omega,twin,
      ite_eq_right (show (2*e+1)%2 ≠ 0 by omega)]
    simp [arc]

theorem partner_active (live : onTree e = true) (V : ℕ) (b : Bool) :
    partner V onTree (arc V e b) = arc V e (!b) := by rw [partner_arc,ite_eq_left live]

theorem partner_inactive (off : onTree e = false) (V : ℕ) (b : Bool) :
    partner V onTree (arc V e b) = arc V e b := by simp [partner_arc,off]

theorem partner_bound (onTree : ℕ → Bool) (ht : t < V+2*E) :
    partner V onTree t < V+2*E := by
  rcases token_cases ht with lt|⟨i,hi,b,rfl⟩
  · rwa [partner_vertex _ lt]
  rw [partner_arc]
  exact arc_lt _ hi _

theorem partner_invol (onTree : ℕ → Bool) (ht : t < V+2*E) :
    partner V onTree (partner V onTree t) = t := by
  rcases token_cases ht with lt|⟨i,_,b,rfl⟩
  · rw [partner_vertex _ lt,partner_vertex _ lt]
  cases live : onTree i <;> simp [partner_arc,live]

theorem Cut.tokens {S : ℕ → Prop} (h : Cut V E home onTree e S) (live : onTree e = true)
    (b : Bool) : Separating (V+2*E) home (partner V onTree) (arc V e b) S := by
  intro t ht
  rw [partner_active live]
  rcases token_cases ht with lt|⟨j,hj,d,rfl⟩
  · rw [partner_vertex _ lt]
    have a := arc_le V e b
    have a' := arc_le V e (!b)
    simp [show t ≠ arc V e b by omega,show t ≠ arc V e (!b) by omega]
  cases active : onTree j with
  | false =>
    have ne : j ≠ e := fun eq => by rw [eq,live] at active; contradiction
    simp [partner_inactive active,arc_inj,ne]
  | true =>
    rw [partner_active active]
    have target := h _ hj active
    cases b <;> cases d <;> simp [arc_inj] <;> first
      | exact target
      | rw [iff_comm (a := S (home (arc V j true)))]; exact target

namespace Spanning

theorem fit (h : Spanning V E home onTree) (t : ℕ) (ht : t < V+2*E) : home t < V := by
  rcases token_cases ht with lt|⟨j,hj,d,rfl⟩
  · exact (h.vertices _ lt).trans_lt lt
  exact h.incidence _ hj d

theorem wiring (h : Spanning V E home onTree) :
    Wiring V (V+2*E) home (partner V onTree) := by
  refine ⟨h.positive,fun _ ht => partner_bound _ ht,fun _ ht => partner_invol _ ht,?_,?_⟩
  · intro t ht ne
    rcases token_cases ht with lt|⟨j,hj,d,rfl⟩
    · exact (ne (partner_vertex _ lt)).elim
    cases live : onTree j with
    | false => exact (ne (partner_inactive live _ _)).elim
    | true =>
      obtain ⟨S,cut⟩ := h.separate _ hj live
      exact ⟨S,cut.tokens live d⟩
  intro P closed
  apply h.connected P
  intro i hi live
  have left := closed _ (arc_lt V hi false)
  have right := closed _ (arc_lt V hi true)
  rw [partner_active live] at left right
  exact ⟨left,right⟩

end Spanning
end GMP.Tour
