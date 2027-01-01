import FastLDMI.Gale.Run

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}


structure Trek (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (P : List (Site V K)) (t : Finset V) : Prop where
  calm : Calm h B s
  march : Journey h B s P t
  fixed : ∀ X ∈ P, X.off f
  dark : ∀ i ∈ t, f i = 0
  iff : ∀ r, sees h B s f r ↔ ∃ X ∈ P, ¬X.off r

theorem MapOK.trek (m : MapOK h B s f P t) : Trek h B s f P t := by
  obtain ⟨_,_,_,v,o⟩ := m
  refine ⟨v.calm,o.march,?_,fun i n => v.off i (o.march.sub n) (o.rest i n),?_⟩
  · intro X k
    obtain ⟨i,n,rfl⟩ := (o.cover _).mp k
    exact v.source _ n
  intro r
  rw [v.exact]
  refine ⟨fun ⟨i,n,z⟩ => ⟨_,(o.cover _).mpr ⟨i,n,rfl⟩,z⟩,?_⟩
  rintro ⟨X,k,z⟩
  obtain ⟨i,n,rfl⟩ := (o.cover _).mp k
  exact ⟨_,n,z⟩

theorem Trek.tail (l : Trek h B (X.zone ∪ s) f (X :: P) t)
    (c : Cross B X.zone s X.normal (B X.pivot)) (v : Journey h B s P t) :
    Trek h B s f P t := by
  have w := (l.march.member (List.mem_cons_self ..)).1
  have r := dark_tail l.calm w.whole c.disjoint
  have e := l.calm.restrict subset_union_left w.whole
  have off := l.fixed _ (List.mem_cons_self ..)
  refine ⟨r,v,fun _ m => l.fixed _ (.tail _ m),l.dark,?_⟩
  intro z
  let y := Arms.piece s z
  have d : X.off y := by
    intro i n
    simp only [y,Arms.piece,if_neg (disjoint_left.mp c.disjoint n),
      if_neg (disjoint_left.mp c.disjoint w.mem),zero_mul]
  have eq (Y) (m : Y ∈ P) : Y.off z ↔ Y.off y := by
    obtain ⟨b,u,_⟩ := v.member m
    unfold Site.off
    apply forall_congr'
    intro i
    apply forall_congr'
    intro n; simp [y,Arms.piece,u n,u b.mem]
  constructor
  · intro u
    have p := u.change (f := f) (g := y) (fun _ n => ⟨rfl,(if_pos n).symm⟩)
    obtain ⟨Y,m,b⟩ := (l.iff _).mp (p.mono subset_union_right)
    have a := (List.mem_cons.mp m).resolve_left (fun k => b (k.symm ▸ d))
    exact ⟨_,a,mt (eq _ a).mp b⟩
  rintro ⟨Y,m,b⟩
  have g := (l.iff y).mpr ⟨Y,.tail _ m,mt (eq Y m).mpr b⟩
  have out (i) (n : i ∈ X.zone) : y i = 0 := if_neg (disjoint_left.mp c.disjoint n)
  rcases separate c e r g with a|a|a|a
  · exact (a.flip.nonzero out).elim
  · exact a.change (fun _ n => ⟨rfl,if_pos n⟩)
  · exact (((w.iff e).mp a.1) off).elim
  exact (a.1.flip.nonzero out).elim

theorem Trek.step (l : Trek h B s f (X :: P) t) :
    ∃ u, Bright h B X ∧ X.off f ∧ s = X.zone ∪ u ∧
      Cross B X.zone u X.normal (B X.pivot) ∧ Trek h B u f P t := by
  obtain ⟨u,w,rfl,c,n⟩ := l.march.step
  exact ⟨u,w,l.fixed _ (.head _),rfl,c,l.tail c n⟩


end
end FastLDMI.Gale
