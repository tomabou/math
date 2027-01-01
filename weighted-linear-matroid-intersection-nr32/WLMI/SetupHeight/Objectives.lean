import WLMI.SetupHeight.Wrappers
import WLMI.FieldHeight.Invoked

/-! # The shared mask, objective transformations and the two copies of the verifier -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
namespace WLMI.Setup
open Twin History WeightBits BodyHeight LV WLMI.Uniform PivotBits.TraceCheck
variable {k t r n a v l b d : ℕ}

abbrev points (r : ℕ) : Link (Dummy.Points r) (Dummy.Points r) :=
  vec (Fin (4*r)) (vec (Fin 12) (vec (Fin r) same))

theorem mask_value (r : ℕ) (ξ : (draw (Dummy.maskSource r)).Space) :
    ∃ x, (draw (Dummy.maskSource r)).load (K:=ℚ) ξ = (points r).repr x := by
  obtain ⟨e,he⟩ := (Twin.Proofs.WLMI.Dummy.maskSource r).loader ℚ
  exact ⟨e.symm ξ,by simpa only [Equiv.apply_symm_apply] using he (e.symm ξ)⟩

theorem init_value (A B : Tab ℚ r n) (w : Fin n → ℚ) (x : Dummy.Points r) (i : Bool) :
    out (tree (Border.init (K:=ℚ) (r:=r) (n:=n) i).program)
      (.prod (inputValue (input A B w)) ((points r).repr x)) =
      inputValue (FieldHeight.prepared A B w x i) := by
  rw [FieldHeight.prepared,((Border.init i).spec (input A B w,x)).1,← input_repr,← input_repr]
  exact PivotBits.TraceCheck.repr (p:=Border.init (K:=ℚ) (n:=n) i)
    (Twin.Proofs.WLMI.Border.init (base (@Eq ℚ)) i) (input A B w,x)

theorem extent_plain (n : ℕ) :
    PivotBits.TraceCheck.plain (tree (Dummy.extentCode (K:=ℚ) (n:=n)).program) = true := by
  apply cat
  · apply fork
    · apply cat
      · apply fork
        · rfl
        · exact PivotBits.TraceCheck.peak
      · rfl
    · apply cat
      · rfl
      · exact PivotBits.TraceCheck.peak
  · rfl

theorem bonus_plain (r n : ℕ) :
    PivotBits.TraceCheck.plain (tree (Dummy.bonusCode (K:=ℚ) (n:=n) r).program) = true := by
  apply cat
  · exact extent_plain n
  · rfl

theorem objective_plain (r n : ℕ) (i : Bool) :
    PivotBits.TraceCheck.plain (tree (Dummy.objectiveCode (K:=ℚ) (n:=n) r i).program) = true := by
  cases i
  · rfl
  apply cat
  · apply fork
    · rfl
    · exact bonus_plain r n
  · rfl

theorem init_plain (r n : ℕ) (i : Bool) :
    PivotBits.TraceCheck.plain (tree (Border.init (K:=ℚ) (r:=r) (n:=n) i).program) = true := by
  apply cat
  · apply fork
    · apply cat
      · rfl
      · apply cat
        · apply fork
          · exact extent_plain n
          · exact bonus_plain r n
        · rfl
    · apply fork
      · rfl
      · apply fork
        · rfl
        · apply cat
          · apply cat
            · rfl
            · exact objective_plain r n i
          · rfl
  · rfl

variable (E : Gauss.Rect ℚ r r a) (P : MM.Product ℚ r (Dummy.size r n) r v)
  (F : Book r (Dummy.size r n) l b t) (Q : MM.Square) (hr : 0 < r) (hd : d.Prime)

theorem objectives (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (h : ∀ x i, SafeShape k (code (single E P F Q hr hd))
      (inputValue (FieldHeight.prepared A B w x i))) :
    SafeShape k (code (bothGoals E P F Q hr hd)) (inputValue (input A B w)) := by
  apply safe_shared
  intro ξ
  obtain ⟨x,hx⟩ := mask_value r ξ
  rw [hx]
  have hh (i : Bool) : SafeShape k (code (goalTrial E P F Q hr hd i))
      (.prod (inputValue (input A B w)) ((points r).repr x)) := by
    apply safe_pre
    · exact free (init_plain r n i)
    rw [init_value]
    exact h x i
  exact safe_duo Model.Build.finishCode rfl (hh true) (hh false)

end WLMI.Setup
