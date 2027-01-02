import NR15.Root.HollowPile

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

theorem Pile.resolve (p : Pile K Q u v H) (a : Half.Inject H)
    (r : Nonsingular K Q) (h : On Q x)
    (m : ∃ f, ∀ y, On Q y → link K y x = mark u y ⬝ᵥ f) : ∃ d, x = mix v d := by
  obtain ⟨f,hf⟩ := m
  obtain ⟨d,rfl⟩ := of_square H p.card a f
  have z := rad_of_link (h.sub (mix_on p.supported d)) fun y hy => by
    rw [link,mulVec_sub,dotProduct_sub,← link,← link,hf y hy,p.mixed hy,sub_self]
  exact ⟨d,sub_eq_zero.mp (r _ z.1 z.2)⟩

def trim (Q : Finset I) (x : I → F) := Schur.extend Q (Schur.cut Q x)

theorem trim_on (Q : Finset I) (x : I → F) : On Q (trim Q x) := extend_on Q _

theorem trim_in (m : i ∈ Q) (x : I → F) : trim Q x i = x i := by
  simp [trim,Schur.extend,m,Schur.cut]

theorem trim_fst (h : On Q x) (y : I → F) : trim Q y ⬝ᵥ x = y ⬝ᵥ x := by
  rw [dotProduct_comm,dotProduct_comm y x]
  exact dot_on h fun _ m => trim_in m _

theorem trim_snd (h : On Q x) (y : I → F) : x ⬝ᵥ trim Q y = x ⬝ᵥ y :=
  dot_on h fun _ m => trim_in m _

variable {E : J → Finset I}

theorem localize (e : ∀ j, On (E j) (v j)) (a : Pairwise (fun i j => Disjoint (E i) (E j)))
    (j : J) (h : On (E j) x) (z : x = mix v d) : x = d j • v j := by
  classical
  ext k
  by_cases m : k ∈ E j
  · rw [z]
    change (∑ l, d l * v l k) = d j * v j k
    rw [sum_eq_single_of_mem j (mem_univ _)]
    intro l _ c
    rw [e l k (fun u => disjoint_left.mp (a c) u m),mul_zero]
  rw [h k m,Pi.smul_apply,e j k m,smul_zero]

theorem Pile.singular (p : Pile K Q u v H)
    (a : ∀ e, mix v e = 0 → e = 0) (b : Nonsingular K Q) :
    ∀ i, ∃ x, On Q x ∧ mark u x i ≠ 0 := by
  classical
  intro i
  obtain ⟨d,r⟩ := of_square H p.card (p.inject a b) (axis F i)
  by_contra! m
  have z := rad_of_link (mix_on p.supported d) fun y q => by
    rw [p.mixed q,r,dot_axis,m y q]
  have g := congrFun r i
  simp [a d (b _ z.1 z.2),axis] at g

end NR15.Root.Hollow
