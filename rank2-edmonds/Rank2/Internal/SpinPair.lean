import Rank2.Internal.SpinCheck

/-! A pair of pivots using charts of eight sites, repeated coordinates
allowed. The last two are the observed ordered pair. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Surface
open Plain (Ix)

abbrev Move := Both Scalar Scalar
abbrev Payload := Both Move (Face 8)
abbrev Feature := Unit ⊕ Unit ⊕ Ix ⊕ (Ix × Ix)
abbrev Goal := Unit ⊕ (Bool × Feature)

def start : Spin Payload := ⟨.fixed (.lit true),fun i j => .fixed (.get .snd i j)⟩
def stage₁ : PowerF Payload := .mul .variableX (.fixed (.seq .fst .fst))
def stage₂ : PowerF Payload := .mul .variableX (.fixed (.seq .fst .snd))
def first := start.pivot 5 stage₁
def second := first.pivot 4 stage₂
def stage (r : Bool) := if r then second else first

def feature (p : Spin Payload) : Feature → PowerF Payload
  | .inl _ => p.base
  | .inr (.inl _) => p.sig 6 7
  | .inr (.inr (.inl u)) => p.tag 6 u
  | .inr (.inr (.inr (u,v))) => p.mark 6 7 u v

def objective : Goal → PowerF Payload
  | .inl _ => second.cross
  | .inr (r,c) => (stage r).feature c

theorem start_deg : Degree start 0 := ⟨le_rfl, fun _ _ => le_rfl⟩
theorem first_deg : Degree first 2 := start_deg.pivot 5 (F := stage₁) le_rfl
theorem second_deg : Degree second 8 := first_deg.pivot 4 (F := stage₂) le_rfl
theorem stage_deg (r : Bool) : Degree (stage r) 8 := by
  cases r
  · exact ⟨first_deg.den.trans (by decide),fun i j => (first_deg.ent i j).trans (by decide)⟩
  · exact second_deg

theorem objective_deg (q : Goal) : (objective q).bound ≤ 48 := by
  rcases q with _ | ⟨r,c⟩
  · exact second_deg.cross
  have h := stage_deg r
  rcases c with _ | _ | u | ⟨u,v⟩
  · exact h.den.trans (by decide)
  · exact (h.sig 6 7).trans (by decide)
  · exact (h.tag 6 u).trans (by decide)
  · exact (h.mark 6 7 u v).trans (by decide)

variable {K : Type} [Field K] [DecidableEq K] {m : ℕ} {s : Fin 6 → Fin m}
    {u v t : K} {M : Surface m K} {Y : Surface 8 K} {i j : Fin m}

def eight {D : Type} (s : Fin 6 → D) (i j : D) : Fin 8 → D :=
  ![s 0,s 1,s 2,s 3,s 4,s 5,i,j]

def carry (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (i j : Fin m) : Payload K :=
  ((u,v),M.part (eight s i j))

def step₁ (M : Surface m K) (s : Fin 6 → Fin m) (u t : K) := M.update (s 5) (t*u)
def step₂ (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K) :=
  (step₁ M s u t).update (s 4) (t*v)

def turn (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K) (r : Bool) :=
  if r then step₂ M s u v t else step₁ M s u t

structure Clear (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K) : Prop where
  left : M.det (s 5) (t*u) ≠ 0
  right : (step₁ M s u t).det (s 4) (t*v) ≠ 0

theorem start_fits (Y : Surface 8 K) (u v t : K) : Fits start ((u,v),Y) t Y := by
  constructor
  · exact (PowerF.at_fixed ..).trans_ne one_ne_zero
  intro i j
  simp only [start,PowerF.at_fixed,val_get,val_snd,val_true,one_mul]

theorem at_first (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K) (i j : Fin m) :
    first.base.atValue (carry M s u v i j) t ≠ 0 ↔ M.det (s 5) (t*u) ≠ 0 := by
  rw [first,carry,(start_fits _ _ _ _).ok,stage₁,PowerF.at_mul,PowerF.at_variable,PowerF.at_fixed]
  rfl

theorem first_fits (h : M.det (s 5) (t*u) ≠ 0) (v : K) (i j : Fin m) :
    Fits first (carry M s u v i j) t ((step₁ M s u t).part (eight s i j)) := by
  have hh : (M.part (eight s i j)).det 5
      (stage₁.atValue ((u,v),M.part (eight s i j)) t) ≠ 0 := ((start_fits _ _ _ _).ok 5 _).mp
        ((at_first M s u v t i j).mpr h)
  have he := (start_fits _ _ _ _).pivot hh
  rw [Surface.part_update] at he
  simp only [stage₁,PowerF.at_mul,PowerF.at_variable,PowerF.at_fixed,val_seq,val_fst] at he
  exact he

theorem at_second (h : M.det (s 5) (t*u) ≠ 0) (v : K) (i j : Fin m) :
    second.base.atValue (carry M s u v i j) t ≠ 0 ↔
      (step₁ M s u t).det (s 4) (t*v) ≠ 0 := by
  rw [second,(first_fits h v i j).ok,stage₂,PowerF.at_mul,PowerF.at_variable,PowerF.at_fixed]
  rfl

theorem Clear.second_fits (h : Clear M s u v t) (i j : Fin m) :
    Fits second (carry M s u v i j) t ((step₂ M s u v t).part (eight s i j)) := by
  have hh := (first_fits h.left v i j).pivot (v := 4) (F := stage₂)
    (((first_fits h.left v i j).ok 4 _).mp ((at_second h.left v i j).mpr h.right))
  rw [Surface.part_update] at hh
  simp only [stage₂,PowerF.at_mul,PowerF.at_variable,PowerF.at_fixed] at hh
  exact hh

theorem Clear.fits (h : Clear M s u v t) (r : Bool) (i j : Fin m) :
    Fits (stage r) (carry M s u v i j) t ((turn M s u v t r).part (eight s i j)) := by
  cases r
  · exact first_fits h.left v i j
  · exact h.second_fits i j

theorem Clear.minor (h : Clear M s u v t) (i j : Fin m) :
    second.cross.atValue (carry M s u v i j) t ≠ 0 ↔
    let N := step₂ M s u v t
    Sack.minor N.lhs N.mid N.rhs s ≠ 0 := by
  rw [(h.second_fits i j).cross,mul_ne_zero_iff,and_iff_right (pow_ne_zero 6
    (h.second_fits i j).valid)]
  rfl

omit [DecidableEq K] in
theorem clear_zero (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) :
    Clear M s u v 0 := by
  constructor <;> rw [zero_mul] <;> apply Surface.det_zero

omit [DecidableEq K] in
theorem turn_zero (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (r : Bool) :
    turn M s u v 0 r = M := by
  simp [turn,step₁,step₂,Surface.update_zero]

theorem direction_iff (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (i j : Fin m) :
    Direction M s u v ↔
    first.base.atValue (carry M s u v i j) 1 ≠ 0 ∧
    second.base.atValue (carry M s u v i j) 1 ≠ 0 ∧
    second.cross.atValue (carry M s u v i j) 1 ≠ 0 := by
  rw [at_first]
  have e : Direction M s u v ↔ Clear M s u v 1 ∧
      let N := step₂ M s u v 1
      Sack.minor N.lhs N.mid N.rhs s ≠ 0 := by
    simp only [Direction,step₂,step₁,one_mul]
    exact ⟨fun h => ⟨⟨by simpa using h.1,by simpa [step₁] using h.2.1⟩,h.2.2⟩,
      fun h => ⟨by simpa using h.1.left,by simpa [step₁] using h.1.right,h.2⟩⟩
  rw [e]
  constructor
  · rintro ⟨hc,hn⟩
    exact ⟨hc.left,(at_second hc.left v i j).mpr hc.right,(hc.minor i j).mpr hn⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have hc : Clear M s u v 1 := ⟨h₁,(at_second h₁ v i j).mp h₂⟩
    exact ⟨hc,(hc.minor i j).mp h₃⟩

end Rank2.Internal.Sack.Spin

