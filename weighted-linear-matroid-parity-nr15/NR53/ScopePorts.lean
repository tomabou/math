import NR53.ForceScope

/-! The selected masks yield an injectively ported support confined to the children of this page. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Fan Rack Ordinary
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}
open Front Hubs
variable {U G : Type} {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D G} {z : Fin n → F} {T : Finset U}
  {d : Fan (Fin n) A H} {f : P × Bool → Fin n} {ι : P ⊕ H → Fin n}
  {L : Set P} {C : Set A} {Y : Set (Fin n)}
variable {S : Set G}
namespace Scope
variable (h : Scope R d f ι S)

section

include h

theorem inside {i : Fin n} (e : i ∈ support d f L C) : R.ofAxis i ∈ S := by
  apply (h.full i).mpr
  rcases e with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
  · exact .inr ⟨j,rfl⟩
  · exact .inl ⟨j,rfl⟩

theorem balanced (v : Arraying.allowed d C) (L : Set P) :
    Balanced R (support d f L C) := by
  constructor
  · rintro _ (⟨⟨i,b⟩,l,rfl⟩|⟨i,l,rfl⟩) _ (⟨⟨j,c⟩,m,rfl⟩|⟨j,m,rfl⟩) e
    · simp [h.direct,h.separate.eq_iff] at e
      rw [e.1,e.2]
    · simp [h.direct,h.axis,h.separate.eq_iff] at e
    · simp [h.direct,h.axis,h.separate.eq_iff] at e
    · simp [h.axis,h.separate.eq_iff] at e
      exact congrArg _ (v.1 l m (Prod.ext e.1 e.2))
  · have change_bit (k : Fin n) (b c : Bool)
        (y : (k,b) ∈ ticket R '' support d f L C) :
        (k,c) ∈ ticket R '' support d f L C := by
      obtain ⟨x,r,e⟩ := y
      rcases r with ⟨⟨i,g⟩,l,rfl⟩|⟨i,l,rfl⟩
      · rw [h.direct,Prod.mk.injEq] at e
        exact ⟨_,.inl ⟨(i,c),l,rfl⟩,by rw [h.direct,e.1]⟩
      · rw [h.axis,Prod.mk.injEq] at e
        have a : ((d.side i).1,(d.side i).2) ∈ d.side '' C := ⟨i,l,rfl⟩
        have t : ((d.side i).1,c) ∈ d.side '' C := by
          cases s : (d.side i).2 <;> rw [s] at a <;> cases c
          · exact a
          · exact (v.2 _).mp a
          · exact (v.2 _).mpr a
          · exact a
        obtain ⟨j,z,w⟩ := t
        exact ⟨_,.inr ⟨j,z,rfl⟩,by rw [h.axis,w]; exact Prod.ext e.1 rfl⟩
    exact fun k => ⟨change_bit k _ _,change_bit k _ _⟩

theorem ports [Fintype U] (v : Arraying.allowed d C) (L : Set P) :
    ∃ T : Finset U, Wedge.confined R S T ∧ Function.Injective (R.port T) ∧
      Set.range (R.port T) = support d f L C := by
  obtain ⟨T,_,a,b⟩ := (h.balanced v L).ports (g:=fun _ => False) h.tip
    (fun _ _ => id)
  refine ⟨T,?_,a,b⟩
  intro i t
  have e : R.tip i ∈ Set.range (R.port T) := ⟨(⟨i,t⟩,false),rfl⟩
  rw [b] at e
  exact h.inside e

end

/-! A principal test only reads the two gates and its own parts. The values at addresses outside the page may be repeated. -/
section

include h

def agrees (R : Hubs D G) (S : Set G) (B M : Matrix (Bool ⊕ Fin n) (Bool ⊕ Fin n) F) :=
  ∀ i ∈ actual {x | R.ofAxis x ∈ S}, ∀ j ∈ actual {x | R.ofAxis x ∈ S}, B i j = M i j

variable {Z M : Matrix (Bool ⊕ Fin n) (Bool ⊕ Fin n) F}

theorem same (b : agrees R S Z M) : Valid Z d f L C ↔ Valid M d f L C := by
  classical
  let V := actual (support d f L C)
  let m : ↥V → Bool ⊕ Fin n := Subtype.val
  have a (i : ↥V) : m i ∈ actual {x | R.ofAxis x ∈ S} := by
    rcases i with ⟨i|i,t⟩
    · trivial
    · exact h.inside t
  have e : Z.submatrix m m = M.submatrix m m :=
    Matrix.ext (fun i j => b _ (a i) _ (a j))
  have x := range_regular Z m
  have y := range_regular M m
  have r : Set.range m = V := Subtype.range_val
  have u : Function.Injective m := Subtype.val_injective
  rw [r,and_iff_right u,e] at x
  rw [r,and_iff_right u] at y
  exact and_congr_right (fun _ => x.symm.trans y)

theorem possible (c : Wedge.confined R S T) (q : R.success z T) :
    ∃ L C, Valid (build D.B D.c z) d f L C := by
  have v := ports_balanced q.inj
  have g : ∀ i ∈ Set.range (R.port T), R.ofAxis i ∈ S := by
    rintro _ ⟨j,rfl⟩
    rw [port_tag]
    exact c _ j.1.property
  refine ⟨{i | f (i,false) ∈ Set.range (R.port T)},_,h.options g v,?_⟩
  rw [h.support_eq g v]
  exact (success.mp q).2

theorem chosen [Fintype U] (q : Valid (build D.B D.c z) d f L C) :
    ∃ T, Wedge.confined R S T ∧ R.success z T ∧ Set.range (R.port T) = support d f L C := by
  obtain ⟨T,t,u,v⟩ := h.ports q.1 L
  exact ⟨T,t,success.mpr ⟨u,by rw [v]; exact q.2⟩,v⟩

end

end Scope

end NR53.Force
