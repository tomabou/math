import NR15.Tier.OAExit
/-! Factor a successful two-probe test at the earliest nonempty
piece. In the first piece the source is zero on the local
response space. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

theorem ends_empty : Ends K h T f i ∅ ↔ f i ≠ 0 := by
  refine ⟨fun a => ?_,fun b => .inl ⟨rfl,b⟩⟩
  rcases a with u|u
  · exact u.2
  exact False.elim (by simpa using u.hit.1.2.2)

theorem ends_live (s : Stars K h) (v : Live h T Y) :
    Ends K h T f i Y ↔ Hit K Y f (K i) := by
  rw [Ends,won_iff s,and_iff_right v,or_iff_right (fun q => v.2.2.ne_empty q.1)]

theorem direct (u : Flat K X) (m : X ⊆ S)
    (e : End S c (axis F i)) (a : ∀ x ∈ slice S c, f ⬝ᵥ x = 0) :
    Hit K X f g ↔ Hit K X c g ∧ f i ≠ 0 := by
  have l (x) (w : Rad K X x) : f ⬝ᵥ x = (c ⬝ᵥ x) * f i := by
    have b := a _ (e.correction (w.1.mono m))
    rwa [dotProduct_sub,dotProduct_smul,dot_axis,smul_eq_mul,sub_eq_zero] at b
  constructor
  · intro y
    refine ⟨fun x w q => y _ w (a _ ⟨w.1.mono m,q⟩),?_⟩
    intro z
    obtain ⟨x,m,t,n⟩ := u g
    exact n (y x m (by rw [l x m,z,mul_zero]) t)
  rintro ⟨y,b⟩ x w q
  rw [l x w] at q
  exact y _ w ((mul_eq_zero.mp q).resolve_right b)

theorem later_factor (v : Flat K Y) (u : f ⬝ᵥ x = 0) :
    Hit K Y (K i) (NR15.Root.Flag.row f g x) ↔ g ⬝ᵥ x ≠ 0 ∧ Hit K Y f (K i) := by
  rw [NR15.Root.Flag.row,u,zero_smul,zero_sub,← neg_smul]
  constructor
  · intro l
    refine ⟨?_,fun z q a b => l.unvector z q b a⟩
    intro y
    obtain ⟨z,q,m,n⟩ := v (K i)
    exact n (l z q m (by rw [y,neg_zero,zero_smul,zero_dotProduct]))
  rintro ⟨a,b⟩
  exact Hit.vector (fun z q r t => b z q t r) (neg_ne_zero.mpr a)

theorem emitter (K : Matrix I I F) (i : I) : emits K (axis F i) = K i := by
  funext j
  change Kᵀ j ⬝ᵥ axis F i = _
  rw [dot_axis]
  rfl

theorem split_first (s : Stars K h) (l : Later K (slice S c) T)
    (b : Disjoint S T) (e : End S c (axis F i)) (a : ∀ x ∈ slice S c, f ⬝ᵥ x = 0)
    (m : Live h S X) (p : Live h T Y) :
    Hit K (X ∪ Y) f g ↔ Won (Realizes K h S c) g X ∧ Ends K h T f i Y := by
  have v := flat_choice s p.2.1 p.2.2
  rw [e.through_group s.form (fun _ t j u => l _ t j (p.1 u)) (b.mono_right p.1)
    m.1 (flat_choice s m.2.1 m.2.2) v,emitter,ends_live s p]
  constructor
  · rintro ⟨x,y,t⟩
    have z := (later_factor v (a _ ⟨y.rad.1.mono m.1,y.orth⟩)).mp t
    exact ⟨⟨_,⟨m,y⟩,z.1⟩,z.2⟩
  rintro ⟨⟨x,⟨_,y⟩,t⟩,u⟩
  exact ⟨_,y,(later_factor v (a _ ⟨y.rad.1.mono m.1,y.orth⟩)).mpr ⟨t,u⟩⟩

end NR15.Tier.OA
