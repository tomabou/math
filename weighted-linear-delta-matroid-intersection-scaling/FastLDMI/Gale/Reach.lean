import FastLDMI.Gale.Trek

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}


def Paired (h : V → V) (s : Finset V) := ∀ i ∈ s, ∃ j, h j = h i ∧ j ≠ i

omit [Fintype V] [DecidableEq V] in
theorem Paired.sub (w : Paired h s) (m : t ⊆ s) : Paired h t := fun _ n => w _ (m n)

theorem Trek.split (l : Trek h B s f (P ++ R) t) :
    ∃ u, Journey h B s P u ∧ Trek h B u f R t := by
  induction P generalizing s with
  | nil => exact ⟨_,.nil _,l⟩
  | cons X P ih =>
    obtain ⟨u,a,_,m,c,n⟩ := l.step
    obtain ⟨v,w,g⟩ := ih n
    exact ⟨_,.cons a m c w,g⟩

theorem Trek.reach (l : Trek h B (X.zone ∪ s) f (X :: P) t)
    (c : Cross B X.zone s X.normal (B X.pivot)) (v : Trek h B s f P t)
    (w : Paired h X.zone) :
    f X.pivot ≠ 0 ∨ sees h B s f (B X.pivot) := by
  have a := (l.march.member (List.mem_cons_self ..)).1
  obtain ⟨i,m,z⟩ := w _ a.mem
  have n := a.whole _ a.mem i m
  have y := l.calm.restrict subset_union_left a.whole
  have p : ¬X.off (Star.unitVec K i) := by
    intro b;have u := b _ n;simp [z] at u
  have g := (l.iff _).mpr ⟨X,.head _,p⟩
  by_cases r : f X.pivot = 0
  · right
    have e (j) (m : j ∈ X.zone) : f j = 0 := by rw [l.fixed _ (.head _) _ m,r,zero_mul]
    rcases separate c y v.calm g with u|u|u|u
    · exact (u.nonzero e).elim
    · exact (u.flip.nonzero (fun j m => unit_supp i n j (disjoint_left.mp c.disjoint.symm m))).elim
    · exact (u.1.flip.nonzero e).elim
    exact u.2.flip
  exact Or.inl r

theorem Trek.contact (l : Trek h B (X.zone ∪ s) f (X :: P) t)
    (c : Cross B X.zone s X.normal (B X.pivot)) (v : Trek h B s f P t)
    (w : Paired h X.zone) (z : f X.pivot = 0) :
    ∃ j ∈ s, B X.pivot j ≠ 0 := by
  by_contra! k
  exact ((l.reach c v w).resolve_left (not_not.mpr z)).flip.nonzero k

theorem Trek.last (l : Trek h B s f [X] t) (w : Paired h s) : f X.pivot ≠ 0 := by
  obtain ⟨_,_,_,rfl,c,v⟩ := l.step
  refine (l.reach c v (w.sub subset_union_left)).resolve_right fun m => ?_
  obtain ⟨_,u,_⟩ := (v.iff _).mp m
  contradiction

theorem Trek.endOf (l : Trek h B s f P t) (w : Paired h s) (m : ∃ i ∈ s, f i ≠ 0) :
    ∃ L X, P = L ++ [X] ∧ f X.pivot ≠ 0 := by
  cases P using List.reverseRecOn with
  | nil =>
    obtain ⟨i,a,b⟩ := m
    exact (b (l.dark i (l.march.last ▸ a))).elim
  | append_singleton L X =>
    obtain ⟨u,a,k⟩ := l.split
    exact ⟨L,X,rfl,k.last (w.sub a.sub)⟩


end
end FastLDMI.Gale
