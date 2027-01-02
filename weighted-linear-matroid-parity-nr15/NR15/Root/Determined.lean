import NR15.Root.Test

/-! Fixed label sets determine their full response even when recovered
by a different order of the product, or by a different decomposition
of the raw product at a stored boundary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs Classical

section
variable {F I H U L : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq L]
  {D : Family F I U} {R : Hubs D H} {Q : H → Tagged F I L} {T : Set H}
  {p s : I → ℤ} {f : L → U}

def Determined (Q : H → Tagged F I L) (T : Set H) :=
  ∀ {J w b x y w' b' x' y'}, Use Q T J w b x y → Use Q T J w' b' x' y' → x = x'

theorem Determined.one (u : Determined Q T) {k} (m : k ∈ T) {J w b x y w' b' x' y'}
    (v : Q k J w b x y) (v' : Q k J w' b' x' y') : x = x' := by
  have l := u (Use.take m v (.empty _)) (Use.take m v' (.empty _))
  simpa using l

theorem reorder (R : Hubs D H) {a b : List U} (e : List.Perm a b) :
    bundle R a = bundle R b := by
  induction e with
  | nil => rfl
  | cons i _ ih => rw [bundle,bundle,ih]
  | swap i j l =>
    have w (k : U) : Exposure (0 : I → ℤ) (fun _ => 1) 0 2 (bothEnds R k) (bothEnds R k) :=
      (Exposure.atom (0 : I → ℤ) (fun _ => 1) _).product
        (Exposure.atom (0 : I → ℤ) (fun _ => 1) _)
    simp only [bundle]
    rw [
      ← mul_assoc,← mul_assoc,(w i).central (fun _ => rfl) rfl (bothEnds R j)]
  | trans _ _ p q => exact p.trans q

theorem deterministic [DecidableEq U] (e : Initial R T p s f Q) :
    Determined Q T := by
  intro J w b x y w' b' x' y' v v'
  obtain ⟨l,n,_,rfl,z⟩ := v.word e
  obtain ⟨r,m,_,rfl,g⟩ := v'.word e
  apply reorder
  apply (List.perm_ext_iff_of_nodup n m).mpr
  intro i
  rw [← List.mem_toFinset,z,← g,List.mem_toFinset]

end

variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L}

variable (a : Data A τ f pay R p s h P T)

theorem determined_lift (z : Layer R p s h P)
    {q : z.Tops → Tagged F (Fin n) L}
    (b : Exact A τ f pay z.hubs z.pile z.parts (z.boss ⁻¹' T) q)
    (d : Determined q (z.boss ⁻¹' T)) :
    Determined (restore z.split q z.boss P) T := by
  have m (k) : Located (grouped (fun i => forget (q i)) z.boss k)
      {i | R.ofAxis i = k} := by
    rw [b.forgetful]
    intro w d x y t
    refine t.place (fun l i _ _ _ _ h => ((z.loaded l).place h).more ?_)
    intro v e
    exact (z.belongs v).symm.trans ((congrArg z.boss e).trans i)
  have takes : Takes (Use q (z.boss ⁻¹' T)) (Use (restore z.split q z.boss P) T)
      z.split.send :=
    Takes.group (fun _ => tracing_takes) m z.split.separates
  intro J w b x y w' b' x' y' v v'
  obtain ⟨r,⟨_,_,e⟩,rfl⟩ := takes v
  obtain ⟨r',⟨_,_,e'⟩,rfl⟩ := takes v'
  rw [d e e']

include a in
theorem sharp [Fintype U] :
    ∃ Q, Exact A τ f pay R h P T Q ∧ Determined Q T := by
  generalize y : mass h = m
  induction m using Nat.strong_induction_on generalizing U H p h with
  | h m ih =>
  by_cases b : ∀ i, (h i).2.1 = 0
  · exact ⟨_,flat a b,deterministic (a.initial b)⟩
  obtain ⟨z⟩ := layer a.saved a.odd
  obtain ⟨q,t,d⟩ := ih _ ((decrease z a.saved a.depth (not_forall.mp b)).trans_eq y)
    (a.lower z) rfl
  exact ⟨_,lift a z t,determined_lift z t d⟩

end NR15.Root.Tags
