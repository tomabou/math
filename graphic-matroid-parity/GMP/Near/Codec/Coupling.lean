import GMP.Near.Codec.Second

/-!
# Soundness and completeness of logical second-coordinate offers
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Visit GMP.Near.Route GMP.Near.Typed

variable {x : Frame} {R K k i j : ℕ} {a b : Entry k} {f d c e : Bool}
    {p q : Code} {u v : Vertex}

theorem iso (walk : Typed.path x f u v) : u = v ∨ u.2.1 < 32 ∧ v.2.1 < 32 := by
  induction walk with
  | refl => exact .inl rfl
  | tail _ step ih =>
    right
    rcases ih with rfl|prev
    · exact ⟨step.src.2,step.dst.2⟩
    exact ⟨prev.1,step.dst.2⟩

theorem couple_bit (h : Sound x R K) (row : Bool)
    (r : Loaded x R true a) (s : Loaded x R false b)
    (leaf : LeafOffer row x a u c) (path : PathOffer (!row) x b v e)
    (walk : Typed.path x false u v)
    (ord : u.2.1 < 32 ∨ v.2.1 < 32) :
    flag ((if row then e else c) = true) = evaluate x.s b.2.2 a.2.1 := by
  have both : u.2.1 < 32 ∧ v.2.1 < 32 := by
    rcases iso walk with rfl|yes
    · exact ord.elim (fun x => ⟨x,x⟩) (fun x => ⟨x,x⟩)
    exact yes
  rcases leaf with rfl|⟨_,rfl⟩
  · obtain ⟨p,g,⟨ok,j,_,rfl,val⟩|⟨_,rfl⟩⟩ := path
    · obtain ⟨hit,sig⟩ := arrived h walk (r.foot_ok h).2.2 rfl
      change j = label (x,p,a.2.1) at sig
      subst j
      have bit := walk.bit
      have raw : flag (color x b p (label (x,p,a.2.1)) = true) = evaluate x.s b.2.2 a.2.1 :=
        combine_eq h g.1 s.trace s.valid g.2.2 ok hit
      cases row
      · exact (show c = color x b p (label (x,p,a.2.1)) from bit).symm ▸ raw
      exact (val rfl).symm ▸ raw
    exact (Nat.lt_irrefl 32 both.2).elim
  exact (Nat.lt_irrefl 32 both.1).elim

theorem second_sound (h : Sound x R K)
    (r : Loaded x R f a) (s : Loaded x R (!f) b)
    (actual : Offer f true x a u c) (query : Offer (!f) false x b v e)
    (walk : Typed.path x f v u) :
    a.1.1 = b.1.1 ∧ (v.2.1 < 32 → flag (e = true) = effect x f a.2 b.2) := by
  have left := (actual.descriptor r h).2.1
  have right := (query.descriptor s h).2.1
  refine ⟨left.symm.trans ((walk.owner h).symm.trans right),?_⟩
  intro ord
  cases f
  · exact couple_bit h false s r query actual walk (.inl ord)
  exact couple_bit h true r s actual query walk.swap (.inr ord)

end GMP.Near.Codec
