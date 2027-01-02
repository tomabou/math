import NR15.Root.HighArm

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


open DNS DNS.Spine
theorem saturated (l : Filled K h univ f) (r : End univ f p) : Saturated K h f := by
  intro g u
  have o : ∀ x ∈ slice univ f, g ⬝ᵥ x = 0 := l g (fun X t => u X t.2.1 t.2.2)
  refine ⟨g ⬝ᵥ p,funext fun i => ?_⟩
  have k := o _ (r.correction (on_axis (mem_univ i)))
  rw [dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,sub_eq_zero,mul_comm] at k
  exact k

theorem client_normal (s : Stars K h) (d : Client h ρ R TestRows A)
    (a : ∀ g, Effective K h S R f g) :
    Normal K h S f ρ (A.map (rename (deliver f))) := by
  have e (g : I → F) : (fun x => g ⬝ᵥ x ≠ 0) ∘ deliver f = test f g := by
    ext x; simp [test,delivered]
  have t (X) (g) : Won (Realizes K h S f) g X ↔ Pass R (test f g) X :=
    (won_iff s).trans (a g X)
  constructor
  · intro g m X w
    have z : Fail (test f g) A := fun v n b =>
      b (by rw [← delivered]; exact m _ (List.mem_map.mpr ⟨v,n,rfl⟩))
    exact d.failed _ (testing f g) z _ ((t X g).mp w)
  · intro H v D p g u n
    obtain ⟨P,w,y,_,rfl⟩ := flag_map
      (show Flagged (fun x => g ⬝ᵥ x ≠ 0) _ H v from
        ⟨⟨D,p⟩,fun _ l q => q (u _ l),n⟩)
    rw [e] at y
    exact (t _ g).mpr (d.found _ (testing f g) _ _ y)
  intro H v D p g u n X l z
  obtain ⟨P,w,y,_,rfl⟩ := flag_map
    (show Flagged (fun x => g ⬝ᵥ x ≠ 0) _ H v from
      ⟨⟨D,p⟩,fun _ l q => q (u _ l),n⟩)
  rw [e] at y
  exact d.top _ (testing f g) _ _ y X l ((t _ g).mp z)

def spark (f : I → F) (i j : I) :=
  (f i • axis F j - f j • axis F i,({i,j} : Finset I))

variable {u : List I}

theorem Arms.normal (s : Stars K h) (m : Arms h ρ S i u) (f : I → F) :
    Normal K h S f ρ (u.map (spark f i)) := by
  have y := client_normal s (m.daily (K:=K)).term.toClient (f:=f) (fun _ => m.last s)
  rw [List.map_map] at y
  have b : rename (deliver f) ∘ rowArm F i = spark f i := by
    ext j
    all_goals simp [spark,rowArm,deliver,row,rename]
  rwa [b] at y

theorem UnitStar.filled (s : Stars K h) (m : UnitStar h i S) (y : c i = 1) :
    Filled K h S c := by
  intro g l x v
  have o (j) (p : j ∈ S) : g j = g i * c j := by
    by_cases e : i = j
    · rw [← e,y,mul_one]
    have v := (m.2 j).mp p
    have e' := Ne.symm e
    have t := l _ (show Live h S {i,j} from ⟨insert_subset m.mem (singleton_subset_iff.mpr p),
      Path.one_choice m.1 v e',⟨i,mem_insert_self ..⟩⟩)
    rw [pair_hit s.form (s.inside i j (m.1.trans v.symm)) e,det,dot_axis,dot_axis,
      dot_axis,dot_axis,y,one_mul,not_not,sub_eq_zero] at t
    exact t
  rw [dotProduct_comm,dot_on (b:=g i • c) v.1 (fun j p => o _ p),dotProduct_smul,
    dotProduct_comm,v.2,smul_zero]

end NR15.Root.Flag
