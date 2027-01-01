import FastLDMI.Gale.Shape

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

structure Calm (h : V → V) (B : Matrix V V K) (s : Finset V) : Prop where
  fix : ∀ i, h (h i) = h i
  alt : Alt B
  whole : Whole h s
  none : ∀ t, t ⊆ s → Shape h t → Reg B t → t = ∅

omit [DecidableEq V] in
theorem Calm.restrict (a : Calm h B s) (n : t ⊆ s) (m : Whole h t) : Calm h B t :=
  ⟨a.fix,a.alt,m,fun u w => a.none u (w.trans n)⟩

theorem Calm.broken (a : Calm h B s) (n : t ⊆ s) (m : Shape h t)
    (x : t.Nonempty) : Broken B t :=
  ⟨a.alt,m.even a.fix,fun y => x.ne_empty (a.none _ n m y)⟩

def sees (h : V → V) (B : Matrix V V K) (s : Finset V) (f g : V → K) :=
  ∃ t ⊆ s, Shape h t ∧ KernelTest B t f g

structure Bright (h : V → V) (B : Matrix V V K) (X : Site V K) : Prop where
  whole : Whole h X.zone
  mem : X.pivot ∈ X.zone
  one : X.normal X.pivot = 1
  power : ∀ r, ¬X.off r → sees h B X.zone X.normal r

theorem sees_iff (v : ∀ i, h (h i) = h i) :
    sees h B univ f g ↔ Star.Pass h B f g := by
  rw [Port.pass_iff]
  constructor
  · rintro ⟨s,_,p,u⟩
    exact ⟨_,(p.pack v).1,by rwa [(p.pack v).2]⟩
  exact fun ⟨_,e,u⟩ => ⟨_,subset_univ _,shape v e,u⟩

theorem sees.localize {C : Matrix V V K} (p : ∀ i ∈ s, ∀ j ∈ s, C i j = B i j)
    (m : ∀ i ∈ s, a i = f i ∧ b i = g i)
    (o : ∀ i ∉ s, a i = 0 ∧ b i = 0 ∧ ∀ j ∈ s, C i j = 0)
    (v : ∀ i, h (h i) = h i) (l : Whole h s)
    (y : Star.Pass h C a b) : sees h B s f g := by
  obtain ⟨_,_,e,u⟩ := (sees_iff v).mpr y
  exact ⟨_,inter_subset_right,e.meet v l,local_test p m o u⟩

omit [DecidableEq V] in
theorem Bright.off_self (w : Bright h B X) : X.off X.normal := fun _ _ => by rw [w.one,one_mul]

omit [DecidableEq V] in
theorem Bright.aligned (w : Bright h B X)
    (p : ∃ c : K, ∀ i ∈ X.zone, f i = c * X.normal i) : X.off f := by
  obtain ⟨c,g⟩ := p
  intro i n;rw [g _ n,g _ w.mem,w.one,mul_one]

theorem Bright.iff (w : Bright h B X) (m : Calm h B X.zone) :
    sees h B X.zone X.normal f ↔ ¬X.off f := by
  refine ⟨?_,w.power _⟩
  rintro ⟨_,n,l,u⟩ e
  have a := m.broken n l (nonempty_of_test u)
  exact (a.signal _ _).mp u (e.silent (Site.Active.inside n (a.flat _)))

theorem two_shapes (b : Binary q) (g : ∀ i ∈ s, h i = q i) (n : t ⊆ s) :
    Shape h t ↔ Whole q t := by
  have p : Shape h t ↔ Shape q t := by
    have z (i) (m : i ∈ t) := g _ (n m)
    unfold Shape
    constructor <;> intro a i m <;> have u := a i m <;>
      obtain ⟨l,j,⟨x,y,f⟩,e⟩ := u
    · rw [←z i m];exact ⟨l,j,⟨x,by rwa [←z j x],by rwa [←z j x]⟩,fun v a =>
        e _ ⟨a.1,by rw [z v a.1];exact a.2⟩⟩
    rw [z i m];exact ⟨l,j,⟨x,by rwa [z j x],by rwa [z j x]⟩,fun v a =>
      e _ ⟨a.1,by rw [←z v a.1];exact a.2⟩⟩
  rw [p]
  constructor
  · intro y;obtain ⟨x,l⟩ := y.pack b.fix;rw [←l];exact b.whole x
  intro y;obtain ⟨_,x,rfl⟩ := y.packed b
  exact shape b.fix x


end
end FastLDMI.Gale
