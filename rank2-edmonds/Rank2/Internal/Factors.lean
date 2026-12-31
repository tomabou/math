import Rank2.Internal.BookRead

/-! Recording a rank-two update without yet changing the base.
A fixed computation produces one row of the left factor. Its static
height estimate is evaluated with the true current entry heights,
independently of the length of the pending correction sum. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Book
open Surface Frag

abbrev FactorInput := Both Scalar (Both (Mat (Fin 2) (Fin 2)) (Mat Unit (Fin 2)))
def rowInput {m : ℕ} {K : Type} [Field K] (M : Surface m K) (r : Fin m) (x : K) (i : Ax m) :
    FactorInput K := (x,M.pivot r, (M.west r).submatrix (fun _ => i) id)

def oneRow : Code FactorInput (Table (Fin 2) Scalar) :=
  .tab fun j => times (Code.get (.seq .snd .snd))
    (Frag.little (Code.get (.seq .snd .fst)) .fst) () j

variable {m k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {h w : ℕ} {x : A K}
    {M : Surface m K} {r : Fin m} {t : K}
    {F : Fetch A m} {z : Code A Scalar}

theorem oneRow_ok (M : Surface m K) (r : Fin m) (t : K) (i : Ax m) :
    val oneRow (rowInput M r t i) = (factors M r t).1 i := by
  funext j
  rw [oneRow,val_tab]
  dsimp only
  rw [← ev_apply,ev_times,ev_little]
  rfl

omit [DecidableEq K] in
theorem rowInput_low (hM : Small g h M) (ht : height g t ≤ h) (r : Fin m) (i : Ax m) :
    Low g h FactorInput (rowInput M r t i) :=
  ⟨ht,fun _ _ => hM _ _,fun _ _ => hM _ _⟩

def factorH (h : ℕ) := max h (cap oneRow*(h+1))

theorem factors_low (hM : Small g h M) (ht : height g t ≤ h) (r : Fin m) :
    Low g (factorH h) (Frame m) (factors M r t) := by
  constructor
  · intro i
    have hs := Cost.static oneRow (rowInput_low hM ht r i)
    rw [oneRow_ok] at hs
    exact hs.low.mono (le_max_right _ _)
  · intro i j
    exact (hM _ _).trans (le_max_left _ _)

def inputs (F : Fetch A m) (r : Fin m) (z : Code A Scalar) (i : Ax m) : Code A FactorInput :=
  .pair z (.pair (.matrix fun p q => F (.addr (vector r p)) (.addr (vector r q)))
    (.matrix fun _ q => F (.addr i) (.addr (vector r q))))

def makeFrame (F : Fetch A m) (r : Fin m) (z : Code A Scalar) : Code A (Frame m) :=
  .pair (.tab fun i => .seq (inputs F r z i) oneRow)
    (.matrix fun p j => F (.addr (vector r p)) (.addr j))

def inputsW (w : ℕ) := Code.matCost 2 2 w + Code.matCost 1 2 w
def frameW (m w : ℕ) :=
  (m*2+1)*(inputsW w+cap oneRow+2) + Code.matCost 2 (m*2+1) w

theorem read_direct (hf : ReadsAt g F x M w h) (i j : Ax m) :
    Cost g (F (.addr i) (.addr j)) x (M i j) w h :=
  hf _ _ _ _ ((Cost.addr g x i).weaken (by decide) le_rfl)
    ((Cost.addr g x j).weaken (by decide) le_rfl)

theorem inputs_ok (hf : ReadsAt g F x M w h) (hz : Cost g z x t 0 h)
    (r : Fin m) (i : Ax m) :
    Cost g (inputs F r z i) x (rowInput M r t i) (inputsW w) h := by
  have hd := Cost.matrix (M := M.pivot r) (p := fun p q => F (.addr (vector r p)) (.addr (vector r q)))
    (fun p q => read_direct hf (vector r p) (vector r q))
  have hw := Cost.matrix (M := (M.west r).submatrix (fun _ : Unit => i) id)
    (p := fun _ q => F (.addr i) (.addr (vector r q))) (fun _ q => read_direct hf i (vector r q))
  have he := hz.pair (hd.pair hw)
  rw [Fintype.card_fin,Fintype.card_unit,Nat.zero_add,max_self,max_self] at he
  exact he

theorem makeFrame_ok (hf : ReadsAt g F x M w h) (hz : Cost g z x t 0 h) (r : Fin m) :
    Cost g (makeFrame F r z) x (factors M r t) (frameW m w) (factorH h) := by
  have ho (i : Ax m) :
      Cost g ((inputs F r z i).seq oneRow) x ((factors M r t).1 i)
        (inputsW w+cap oneRow) (factorH h) := by
    have he := (inputs_ok hf hz r i).fixed oneRow
    rw [oneRow_ok] at he; exact he
  have hl := Cost.table ho
  have hr := Cost.matrix (M := M.north r) (p := fun p j => F (.addr (vector r p)) (.addr j))
    (fun p j => read_direct hf (vector r p) j)
  rw [Read.ax_card] at hl hr
  rw [Fintype.card_fin] at hr
  exact (hl.pair hr).weaken le_rfl (max_le le_rfl (le_max_left _ _))

end Rank2.Internal.Book
