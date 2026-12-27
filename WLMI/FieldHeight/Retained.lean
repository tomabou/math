import WLMI.FieldHeight.Polynomial

/-! # The same sixth-degree bound in all three representations -/
noncomputable section
namespace WLMI.FieldHeight
open Height Epilogue Skin.Final History WLMI.Uniform WLMI.Flag Scalar
variable {r n N : ℕ} {A B : Tab ℚ r n} {x : Dummy.Points r}

theorem each_mono {K : Type} [Field K] {P Q : K → Prop} {D : Dictionary K r}
    (h : D.each P) (f : ∀ x, P x → Q x) : D.each Q := by
  cases D with
  | dense _ => exact fun i j => f _ (h i j)
  | pack _ => exact ⟨fun i j => f _ (h.1 i j),fun i j => f _ (h.2.1 i j),
      fun i => f _ (h.2.2 i)⟩

variable {D : Dictionary ℚ (rank r)} {z : Alphabet ℚ (width N n)}

theorem retained_first (h : Domain r n) (w : Fin n → ℚ)
    (hp : ProgramPath (Matrix.of (Dummy.side true x A)) (Matrix.of (Dummy.side false x B))
      (rank r) (radix ℚ (width N n)) z D) :
    D.each (fun t => WeightBits.Height t (chartBound N (inputBits A B w))) :=
  each_mono (first_path hp) fun _ he => chart he (scheduled h N A B w).1

theorem retained_second (h : Domain r n) (w : Fin n → ℚ)
    {u : Wt (Dummy.size r n)} {v : Coins r (Dummy.size r n)}
    (hp : ProgramPath (Matrix.of (Dummy.side true x A)) (Matrix.of (Dummy.side false x B))
      (rank r) (randomWord (width N n) (padded A B x u) v) z D) :
    D.each (fun t => WeightBits.Height t (chartBound N (inputBits A B w))) :=
  each_mono (second_path hp) fun _ he => chart he (scheduled h N A B w).2.1

theorem retained_third (h : Domain r n) (w : Fin n → ℚ)
    {E : Type} [Field E] [Algebra ℚ E]
    {c : Uniform.Ticket (Setup.degree (width N n))} (g : Generator ℚ E c)
    [DecidableEq (FieldVec g.b)] (hl : width N n ≤ Setup.degree (width N n))
    {z : Alphabet (FieldVec g.b) (width N n)} {D : Dictionary (FieldVec g.b) (rank r)}
    (hp : ProgramPath ((Matrix.of (Dummy.side true x A)).map (inclusion g.b))
      ((Matrix.of (Dummy.side false x B)).map (inclusion g.b)) (rank r) (letters g.b hl) z D) :
    D.each (fun t => ∀ i, WeightBits.Height (load t i) (chartBound N (inputBits A B w))) := by
  let _ : NeZero (Setup.degree (width N n)) := ⟨(Setup.prime_degree _).1.ne_zero⟩
  exact each_mono (third_path g hl hp) fun _ he i => chart (he i) (scheduled h N A B w).2.2

end WLMI.FieldHeight
