import NR15.Root.HollowShade

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

theorem Shade.contacts (b : Shade K Q R E s) {j : J} (h : Rad K (E j) x) (u : s j ⬝ᵥ x = 0) :
    ∃ t, Contacts K Q (colors E s) x t := by
  classical
  have a (k : J) : ∃ t : F, ∀ i ∈ E k, (K *ᵥ x) i = t * s k i := by
    apply scalar_of
    intro y m
    by_cases e : k = j
    · subst k; exact h.dot m.1
    exact b.wall _ _ e _ _ m ⟨h.1,u⟩
  choose t ht using a
  refine ⟨t,fun i p => ?_⟩
  obtain ⟨k,m⟩ := b.cover i p
  change (K *ᵥ x) i = ∑ l, t l * trim (E l) (s l) i
  rw [sum_eq_single_of_mem k (mem_univ _),trim_in m,ht _ _ m]
  exact fun l _ e => by
    rw [trim_on _ _ _ (fun q => disjoint_left.mp (b.apart e) q m),mul_zero]

theorem Shade.force (b : Shade K Q R E s) (r : Nonsingular K R)
    (h : Rad K Q x) (z : mark (colors E s) x = 0) : x = 0 := by
  refine r _ (h.1.mono b.sub) ?_
  intro i m
  by_cases l : i ∈ Q
  · exact h.2 i l
  rw [b.room.expand h.1 z,mulVec_sum,Finset.sum_apply]
  exact sum_eq_zero fun j _ => b.outer _ m l j _ ⟨trim_on _ _,b.room.each x h.1 z j⟩

theorem Shade.deleted (b : Shade K Q R E s) (r : Nonsingular K R) : Nonsingular K Q := by
  choose v h u n using fun j => b.flat j (s j)
  choose t ht using fun j => b.contacts (h j) (u j)
  let H : Matrix J J F := (Matrix.of t)ᵀ
  have p : Pile K Q (colors E s) v H :=
    .of_axes b.alt rfl (fun j => (h j).1.mono (b.inside j)) ht
  have q : Half.Inject H := by
    intro d z
    have g := rad_of_link (mix_on p.supported d) fun y a => by
      rw [p.mixed a,z,dotProduct_zero]
    refine independent (fun j => (h j).1) n b.apart _ (b.force r g ?_)
    ext i
    rw [mark,mixed,dotProduct_comm]
    apply sum_eq_zero
    intro j _
    change d j * (v j ⬝ᵥ colors E s i) = 0
    rw [dotProduct_comm]
    have e : colors E s i ⬝ᵥ v j = 0 := congrFun (b.room.own j _ ⟨(h j).1,u j⟩) i
    rw [e,mul_zero]
  exact fun _ w k => b.force r ⟨w,k⟩ (p.kill q ⟨w,k⟩)

end NR15.Root.Hollow
