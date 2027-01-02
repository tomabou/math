import NR15.Tier.FoldSurveyCost
/-! Complete panel from the erased history, window and axis labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

open NR53.Branched
variable {K : Grid F} {a₀ : Mem ℕ}

def mount (x : Cabinet F) (K : Grid F) (tags : Mem ℕ × Mem ℕ) : Panel F :=
  ((Uncut.thin x,survey x K),output x,Track.paths x,tags)

theorem sound [Fintype U] (b : Stacked R x P)
    (v : Window.Stored (Branched.close x a₀) K) : Level.Sound n x := by
  apply Level.sound b.root.data
  have w : Bands.Ordered (Level.width x) x := v.order
  rw [show Level.width x = n from b.root.data.length] at w
  exact w

theorem surface [Fintype U] (b : Stacked R x P)
    (y : Drain.Data B τ f₀ pay R (evalAt n x.1.1.1.2)
      (Front.paint n x.1.1) (piles n x) P T)
    (v : Window.Stored (Branched.close x a₀) K)
    (g : Sums n x) : Full n x (survey x K) := by
  have p := sound b v
  have a := v.grid
  rw [show Window.axes (Branched.close x a₀) = n from p.dim] at a
  obtain ⟨A,ρ,C,M,w,e⟩ := a
  change Uncut A ρ (piles n x) (currentPin n x) (entries n x) C M at w
  obtain ⟨i,j⟩ := Phys.printed (z:=x) b.root.data
  rw [i,j] at w
  exact full p e (initial p b y w) g

theorem ready [Fintype U] {f : Fin m → G} {tags : Mem ℕ × Mem ℕ}
    (b : Stacked R x P)
    (y : Drain.Data B τ f₀ pay R (evalAt n x.1.1.1.2)
      (Front.paint n x.1.1) (piles n x) P T)
    (v : Window.Stored (Branched.close x a₀) K)
    (g : Sums n x)
    (a : ∀ i : Fin n, ∃ j : Fin n, tags.1 i.val = j.val ∧ j ≠ i ∧ τ.name i = τ.name j)
    (c : ∀ i : Fin n, ∃ j : Fin m, τ.name i = f j ∧ tags.2 i.val = j.val) :
    (mount x K tags).Ready x τ f :=
  ⟨rfl,sound b v,g,surface b y v g,valid _,more _,Track.packed _,a,c⟩

variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ}
  (p₀ : ∀ i, Level.Sound (t i) (u i)) {σ : ℝ}

include p₀ in
theorem pay_mount (l : 5/4 < σ) (K : I → Grid F) (tags : I → Mem ℕ × Mem ℕ) :
    Paid F (fun i => ((Uncut.thin (u i),K i),tags i))
      (fun i => mount (u i) (K i) (tags i)) (fun i => fee σ (u i)) := by
  let h := fun i => ((Uncut.thin (u i),K i),tags i)
  have b := budget σ u
  have r := (Fixed.var (F:=F)).fst.fst.paid h b
  have a := (Fixed.var.fst.paid h b).seq (pay_survey p₀ l K)
  have d := ((pay_output p₀).pair ((pay_book p₀).seq (Track.pay_paths p₀))).mono
    (fun i => small_fee σ (u i))
  exact (r.pair a).pair ((r.seq d).fst.pair ((r.seq d).snd.pair (Fixed.var.snd.paid _ b)))

end Wave
end NR15.Tier.Fold
