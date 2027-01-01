import FastLDMI.Gale.Journey

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

omit [DecidableEq V] in
theorem sees.change (m : sees h B s a b) (v : ∀ i ∈ s, a i = f i ∧ b i = g i) :
    sees h B s f g := by
  obtain ⟨t,k,w,y⟩ := m
  exact ⟨_,k,w,kernel_congr y (fun _ _ _ _ => rfl) (fun _ l => v _ (k l))⟩

theorem sees.scale (m : sees h B s a b) (u : Calm h B s)
    (c : K) (v : ∀ i ∈ s, b i = c * g i) : sees h B s a g := by
  obtain ⟨t,k,w,y⟩ := m
  have l := u.broken k w (nonempty_of_test y)
  refine ⟨_,k,w,(l.signal _ _).mpr ?_⟩
  have p := (l.signal _ _).mp y
  intro z
  rw [dotProduct_comm,support_dot (l.flat _).1.1 (w := c • g) (fun j n => v j (k n)),
    dotProduct_comm,smul_dotProduct,z,smul_zero] at p
  contradiction

theorem dark_tail (c : Calm h B (s ∪ t)) (w : Whole h s) (d : Disjoint s t) :
    Calm h B t := by
  refine c.restrict subset_union_right ?_
  have e := c.whole.diff w
  rwa [union_sdiff_cancel_left d] at e

theorem Journey.forward (l : Journey h B s P t) (c : Calm h B s)
    (y : sees h B s f g) (z : ∀ i ∈ s, i ∉ t → g i = 0) :
    sees h B t f g ∨ ∃ X ∈ P, sees h B t (B X.pivot) g := by
  induction P generalizing s f with
  | nil => rw [←l.last];exact Or.inl y
  | cons X P ih =>
    obtain ⟨u,m,rfl,k,n⟩ := l.step
    have a := c.restrict subset_union_left m.whole
    have b := dark_tail c m.whole k.disjoint
    have e (i) (p : i ∈ X.zone) := z i (mem_union_left _ p)
      (disjoint_left.mp (k.disjoint.mono_right n.sub) p)
    have pass (w) (j : sees h B u w g) :=
      ih n b j (fun i h => z i (mem_union_right _ h))
    rcases separate k a b y with x|x|x|x
    · exact (x.flip.nonzero e).elim
    · exact (pass f x).imp_right fun ⟨Y,l,d⟩ => ⟨_,.tail _ l,d⟩
    · right;rcases pass _ x.2 with q|⟨Y,l,q⟩
      · exact ⟨_,.head _,q⟩
      exact ⟨_,.tail _ l,q⟩
    exact (x.1.flip.nonzero e).elim

theorem Journey.cut (l : Journey h B s P (t ∪ u)) (c : Calm h B s)
    (p : Whole h t) (d : Cross B t u a b)
    (y : sees h B s f g) (z : ∀ i ∈ s, i ∉ t → g i = 0) :
    sees h B t f g ∨ (∃ X ∈ P, sees h B t (B X.pivot) g) ∨ sees h B t a g := by
  have m := c.restrict l.sub (l.whole c.whole)
  have q := m.restrict subset_union_left p
  have r := dark_tail m p d.disjoint
  have cut (x) (h' : sees h B (t ∪ u) x g) : sees h B t x g ∨ sees h B t a g := by
    have e (i) (w : i ∈ u) := z i (l.sub (mem_union_right _ w))
      (disjoint_left.mp d.disjoint.symm w)
    rcases separate d q r h' with n|n|n|n
    · exact Or.inl n
    · exact (n.flip.nonzero e).elim
    · exact (n.2.flip.nonzero e).elim
    exact Or.inr n.1
  rcases l.forward c y (fun i h n => z i h (fun j => n (mem_union_left _ j))) with
    k|⟨X,m,k⟩
  · exact (cut _ k).imp_right Or.inr
  exact Or.inr ((cut _ k).imp_left fun h => ⟨X,m,h⟩)


end
end FastLDMI.Gale
