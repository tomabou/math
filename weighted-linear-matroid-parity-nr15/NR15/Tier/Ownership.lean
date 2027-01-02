import NR15.Tier.SectorRegular

/-! The old board is compiled just once. At a single top pin the
wire names are precisely the directory hits with that pin, together
with the last parity wire. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset

variable {F I E V J H : Type} [Field F] [Fintype V] [Fintype E] [Fintype H] [Fintype J]
  [Fintype I] [DecidableEq V] [DecidableEq I]
  {T : Board F I E V} {D : Trail V} {a root : I → I} {p s w : I → ℤ}
  {M : Matrix I I F → Matrix I I F} {j : I}
  {f : J ↪ I} {d : H ↪ Option E}

structure Owned (T : Board F I E V) (a : I → I) (j : I) (f : J ↪ I) (d : H ↪ Option E) : Prop where
  original : ∀ i, i ∈ Set.range f ↔ a i = j
  wire : ∀ e, some e ∈ Set.range d ↔ a (T.anchor (T.names.extra e false)) = j
  shade : none ∈ Set.range d

namespace Owned
variable (q : Owned T a j f d) (c : T.Sound D s w root a p M)
include q c

theorem end_at (e : E) (b : Bool) :
    some e ∈ Set.range d ↔ a (T.anchor (T.names.extra e b)) = j := by
  cases b
  · exact q.wire _
  rw [← c.pair,q.wire]

theorem range_old (v : V) :
    oldAt v ∈ Set.range (send (T.finish p 0) f d) ↔ a (T.anchor v) = j := by
  constructor
  · rintro ⟨i|⟨h,b⟩,z⟩
    · change oldAt (T.names.first (f i)) = oldAt v at z
      have e : T.names.first (f i) = v := by simpa [oldAt] using z
      rw [← e,c.original]
      exact (q.original _).mp (Set.mem_range_self i)
    change (T.finish p 0).names.extra (d h) b = oldAt v at z
    cases e : d h with
    | none =>
      rw [e] at z
      cases b
      · change none = some (some v) at z
        cases z
      · change some none = some (some v) at z
        cases z
    | some k =>
      rw [e] at z
      have u : T.names.extra k b = v := by
        change oldAt (T.names.extra k b) = oldAt v at z
        simpa [oldAt] using z
      rw [← u]
      exact (q.end_at c k b).mp ⟨h,e⟩
  · obtain ⟨i|⟨k,b⟩,rfl⟩ := T.names.surjective v
    · change a (T.anchor (T.names.first i)) = j → _
      rw [c.original,← q.original]
      rintro ⟨i,rfl⟩
      exact ⟨.inl i,rfl⟩
    change a (T.anchor (T.names.extra k b)) = j → _
    rw [← q.end_at c k b]
    rintro ⟨h,e⟩
    refine ⟨.inr (h,b),?_⟩
    change (T.finish p 0).names.extra (d h) b = _
    rw [e]
    rfl

theorem closed : Closed (T.finish p 0) f d := by
  rintro (_|e) h
  · exact False.elim (h q.shade)
  intro v g
  obtain ⟨x,b,y⟩ := g
  have r := (q.range_old c x).mp ⟨v,y.symm⟩
  apply h
  apply (q.wire e).mpr
  have u := c.fits.split e e
  by_cases l : T.names.extra e false ∈ T.cuts.part e
  · exact (c.held e _ l _ b).trans r
  have m : T.names.extra e true ∈ T.cuts.part e := by
    by_contra k
    exact (u.mp (iff_of_false l k)) rfl
  rw [c.pair]
  exact (c.held e _ m _ b).trans r

theorem isolated : Isolated (T.finish p 0) f d := by
  intro v y h
  obtain ⟨i,e⟩ := q.shade
  rcases y with _|(_|y)
  · exact False.elim (h ⟨.inr (i,false),show (T.finish p 0).names.extra (d i) false = _ by
      rw [e];rfl⟩)
  · exact False.elim (h ⟨.inr (i,true),show (T.finish p 0).names.extra (d i) true = _ by
      rw [e];rfl⟩)
  generalize b : send (T.finish p 0) f d v = u
  rcases u with _|(_|x)
  · rfl
  · rfl
  have r := (q.range_old c x).mp ⟨v,b⟩
  have n := mt (q.range_old c y).mpr h
  change T.mat x y + plug T.port (0 : Matrix I I F) x y = 0
  have z : T.mat x y = 0 := by
    by_contra w
    exact n ((c.inside _ _ w).symm.trans r)
  rw [z,zero_add]
  by_contra u
  obtain ⟨_,_,_,_,t⟩ := plug_hit u
  exact t rfl

theorem no_contact (B : Matrix I I F) (bl : ∀ i k, a i = a k → B i k = 0)
    (u v : Terminal J H) :
    let l := send (T.finish p 0) f d
    (T.finish p B).mat (l u) (l v) = (T.finish p 0).mat (l u) (l v) := by
  dsimp only
  generalize e : send (T.finish p 0) f d u = x
  generalize b : send (T.finish p 0) f d v = y
  rcases x with _|(_|x) <;> rcases y with _|(_|y) <;> try rfl
  have s := (q.range_old c x).mp ⟨u,e⟩
  have t := (q.range_old c y).mp ⟨v,b⟩
  change T.mat x y + plug T.port B x y = T.mat x y + plug T.port (0 : Matrix I I F) x y
  have z : plug T.port B x y = 0 := by
    by_contra w
    obtain ⟨i,k,rfl,rfl,r⟩ := plug_hit w
    rw [c.center] at s t
    exact r (bl _ _ (s.trans t.symm))
  rw [z]
  congr 1
  symm
  by_contra w
  obtain ⟨_,_,_,_,r⟩ := plug_hit w
  exact r rfl

end Owned
end NR15.Tier.Sector
