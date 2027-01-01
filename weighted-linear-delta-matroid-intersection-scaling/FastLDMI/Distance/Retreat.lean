import FastLDMI.Distance.Shorten

/-! # Shortening at one or both ends of a contact -/
open Finset LDMI
namespace FastLDMI.Distance
open Numeric Arbor
noncomputable section
variable {T W V I : Type} [DecidableEq W] {B : Tree T W}
    {x y z : W} {r : ℕ} {d e u : W → ℕ} {D : MatrixD V W}

def Clear (B : Tree T W) (u d : W → ℕ) :=
  ∀ x ∈ B.verts, d x ≠ 0 → u x ≤ d x

def debit (B : Tree T W) (u d : W → ℕ) := B.verts.sup (fun i => if d i = 0 then u i else 0)

omit [DecidableEq W] in
theorem pays (u : W → ℕ) (v : x ∈ B.verts) (e : d x = 0) : u x ≤ debit B u d := by
  unfold debit
  exact (show u x ≤ if d x = 0 then u x else 0 by simp [e]).trans (Finset.le_sup (f := fun i => if d i = 0 then u i else 0) v)

omit [DecidableEq W] in
theorem debit_at (u d : W → ℕ) (h : B.verts.Nonempty) :
    debit B u d = 0 ∨ ∃ x ∈ B.verts, d x = 0 ∧ debit B u d = u x := by
  obtain ⟨i,t,v⟩ := B.verts.exists_mem_eq_sup h (fun i => if d i = 0 then u i else 0)
  by_cases e : d i = 0
  · exact Or.inr ⟨i,t,e,v.trans (if_pos e)⟩
  exact Or.inl (v.trans (if_neg e))

theorem one (s : B.Shape) (l : B.Legal u) (p : Label B d) (q : Label B e)
    (k : Clear B u e) (v : x ∈ B.verts) (w : d x = 0) (n : point B d ≠ point B e) :
    dist (B.shorten u) (point _ (project B u d)) (point _ (project B u e)) + u x ≤
      dist B (point B d) (point B e) := by
  have a : e x ≠ 0 := by
    intro z
    exact n (same_iff.mpr fun i h => (p.from v w h).trans (q.from v z h).symm)
  rw [(p.projected s l).anchor (q.projected s l) v (project_zero u v w),p.anchor q v w]
  have := project_direct e u v
  have := k _ v a
  omega

theorem both (s : B.Shape) (l : B.Legal u) (p : Label B d) (q : Label B e)
    (v : x ∈ B.verts) (w : d x = 0) (b : y ∈ B.verts) (a : e y = 0)
    (n : point B d ≠ point B e) :
    dist (B.shorten u) (point _ (project B u d)) (point _ (project B u e)) + u x + u y ≤
      dist B (point B d) (point B e) := by
  have t : y ≠ x := by
    rintro rfl
    exact n (same_iff.mpr fun i h => (p.from v w h).trans (q.from v a h).symm)
  rw [(p.projected s l).anchor (q.projected s l) v (project_zero u v w),
    (q.projected s l).from b (project_zero u b a) v,p.anchor q v w,q.from b a v]
  obtain ⟨_,h⟩ := s.path l b v t
  omega

theorem shortening (s : B.Shape) (l : B.Legal u) (p : Label B d) (q : Label B e)
    (r : Clear B u d) (k : Clear B u e) (n : point B d ≠ point B e) :
    dist (B.shorten u) (point _ (project B u d)) (point _ (project B u e)) +
      debit B u d + debit B u e ≤ dist B (point B d) (point B e) := by
  rcases debit_at u d s.nonempty with z|⟨x,v,w,z⟩ <;>
    rcases debit_at u e s.nonempty with j|⟨y,b,a,j⟩ <;> rw [z,j]
  · simpa using contraction B u d e
  · rw [add_zero,dist_comm,dist_comm (B := B)]
    exact one s l q p r b a (Ne.symm n)
  · rw [add_zero]; exact one s l p q k v w n
  exact both s l p q v w b a n

def spent (B : Tree T W) (u : W → ℕ) (D : MatrixD V W) : V → ℤ :=
  fun i => debit B u (D i)

theorem retreat (s : B.Shape) (l : B.Legal u) (p : ∀ i, Label B (D i))
    (q : ∀ i, Clear B u (D i)) {t : Finset V} {a : ℤ}
    (reach : ∀ i ∈ t, ∃ v ∈ B.verts, D i v = 0 ∧ a ≤ (u v : ℤ)) :
    Retreat (sites B D) (fare B) (sites (B.shorten u) (shift B u D)) (fare _)
      (spent B u D) a t := by
  refine ⟨fun _ => Int.natCast_nonneg _,?_,?_,fun _ _ => project_same u,?_⟩
  · intro i j h e
    obtain ⟨v,b,y,m⟩ := reach j h
    have z := pays u b (((same_iff.mp e v b).symm).trans y)
    unfold spent; omega
  · intro i j n
    unfold fare sites shift spent
    exact_mod_cast shortening s l (p i) (p j) (q i) (q j) n
  intro i; simp [fare]

omit [DecidableEq W] in
theorem clear_unit (h : ∀ i, u i ≤ 1) (d : W → ℕ) : Clear B u d := by
  intro i _ e; have := h i; omega

end
end FastLDMI.Distance
