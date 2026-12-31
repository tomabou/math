import Rank2.Internal.SpinPacket

/-! A simultaneous avoidance call covers every chart and also excludes
all points in the sample buffer. Padding the buffer with zero causes
no problem, since one extra linear test per slot is budgeted. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Polynomial Surface

abbrev Basis (d m : ℕ) := Both (Focus d m) Move
abbrev Buffer (d m : ℕ) := Both (Basis d m) (Point samples)
abbrev Task (m : ℕ) := (Fin m × Fin m × Goal) ⊕ Fin samples

def amount (m : ℕ) := Online.Numbered.size (Task m)
def order (m : ℕ) : Fin (amount m) ≃ Task m := (Online.Numbered.code (I := Task m)).symm
abbrev Avoid (d m : ℕ) := Fast.Avoid d (amount m) 48

variable {m n d h w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r : Directory m} {u v : K}
    {F : Avoid d m} {P : ℕ[X]}

def basis (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Fin 6 → Fin m) (r : Directory m) (u v : K) : Basis d m K :=
  (focus z a C b s r,u,v)

def rule : PowerF Scalar := .sub .variableX (.fixed .arg)
def exclude := rule.vector 49

theorem exclude_ok (x t : K) : Fast.value (val exclude x) t = t - x := by
  rw [exclude,PowerF.vector_ok _ (show rule.bound < 49 from by decide)]
  change rule.atValue x t = _
  rw [rule,PowerF.at_sub,PowerF.at_variable,PowerF.at_fixed,val_arg]

def tests (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (c : Fin samples → K) :
    Task m → Fin 49 → K
  | .inl (i,j,e) => val (coeff e) (carry M s u v i j)
  | .inr i => val exclude (c i)

def sights (d m : ℕ) : Code (Buffer d m) (Probe d m) := .seq (.seq .fst .fst) .fst

def write (d m : ℕ) : Task m → Code (Buffer d m) (Point 49)
  | .inl (i,j,e) => emit (sights d m) (.seq .fst .snd) i j e
  | .inr i => .seq (.atIdx .snd i) exclude

def fee := max emitW (2 + cap exclude)
def high (h : ℕ) := max (emitH h) (max h (cap exclude * (h+1)))

theorem write_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) {c : Fin samples → K}
    (hc : Low g h (Point samples) c) (e : Task m) :
    Cost g (write d m e) (basis z a C b s r u v,c)
      (tests (initial a C b) s u v c e) fee (high h) := by
  rcases e with ⟨i,j,e⟩|i
  · have hp := Peek.fst (A := Basis d m) (B := Point samples) g (basis z a C b s r u v) c
    exact (emit_ok hi hp.left.left (hp.right.cost hv) i j e).weaken
      (le_max_left ..) (le_max_left ..)
  · have hq := Cost.snd (A := Basis d m) (basis z a C b s r u v) hc
    exact ((hq.get i).fixed exclude).weaken (le_max_right ..) (le_max_right ..)

def letters (d m : ℕ) : Code (Buffer d m) (Point d) := Cut.Docket.letters ((sights d m).seq .fst)

def draw (F : Avoid d m) : Code (Buffer d m) Scalar :=
  .seq (.pair (letters d m) (.tab fun i => write d m (order m i))) F

def drawW (m w : ℕ) := amount m * (fee+2) + w
def drawH (P : ℕ[X]) (m h : ℕ) :=
  max (max h (high h)) (P.eval (h+amount m+high h))

theorem draw_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) {c : Fin samples → K}
    (hc : Low g h (Point samples) c) (hf : Fast.Avoids F w P) :
    ∃ t, Cost g (draw F) (basis z a C b s r u v,c) t (drawW m w) (drawH P m h) ∧
      height g t ≤ h ∧ Picked (initial a C b) s u v t ∧ ∀ i, t ≠ c i := by
  let M := initial a C b
  let L := fun i => tests M s u v c (order m i)
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g (basis z a C b s r u v) c
  have hz := hp.left.left.left.left.left.left.cost (h := h) hi.low.1.1.1
  have he := Cost.table (p := fun i => write d m (order m i))
    (v := L) (fun i => write_ok hi hv s r hc (order m i))
  rw [Fintype.card_fin] at he
  have ha : Stage.Alphabet g h z := ⟨hi.inj,hz.low⟩
  obtain ⟨t,ht,⟨i,hi'⟩,hr⟩ := hf K g h (high h) z L ha he.low
  have hb : height g t ≤ h := by rw [←hi']; exact ha.2 _
  have hq : Cost g F (z,L) t w (drawH P m h) :=
    ⟨ht.weaken le_rfl (le_max_right ..),hb.trans ((le_max_left ..).trans (le_max_left ..))⟩
  have hh (e : Task m) :
      (∃ x, Fast.value (tests M s u v c e) x ≠ 0) → Fast.value (tests M s u v c e) t ≠ 0 := by
    obtain ⟨l,rfl⟩ := (order m).surjective e
    exact hr l
  refine ⟨t,((hz.pair he).seq hq).weaken (by rw [zero_add]; exact le_rfl)
    (max_le (le_max_left ..) le_rfl),hb,?_,?_⟩
  · intro i j e x hx
    have hy := hh (.inl (i,j,e))
    rw [←coeff_ok] at hx ⊢
    exact hy ⟨x,hx⟩
  · intro i
    have hy := hh (.inr i)
    apply sub_ne_zero.mp
    rw [←exclude_ok]
    exact hy ⟨c i + 1,by rw [tests,exclude_ok];simp⟩

end Rank2.Internal.Sack.Spin
