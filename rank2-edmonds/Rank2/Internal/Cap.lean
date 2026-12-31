import Rank2.Rules
import Rank2.Height

/-! A coarse static bound for fixed-size fragments of the machine.
This is used only for computations with boundedly many scalar inputs
and instructions, never for a variable-length loop of arithmetic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Run

variable {K : Type} [Field K] {A B D : Wire} {g : Gauge K} {b c w r : ℕ}

def Low (g : Gauge K) (b : ℕ) : (A : Wire) → A K → Prop
  | .field, v => height g v ≤ b
  | .fixed _, _ => True
  | .prod A B, v => Low g b A v.1 ∧ Low g b B v.2
  | .table _ A, v => ∀ i, Low g b A (v i)

theorem Low.mono {x : A K} (h : Low g b A x) (he : b ≤ c) :
    Low g c A x := by
  induction A with
  | field => exact Nat.le_trans h he
  | fixed => trivial
  | prod A B ha hb =>
    rw [Low] at h ⊢; exact ⟨ha h.1,hb h.2⟩
  | table _ A ih =>
    rw [Low] at h ⊢; exact fun i => ih (h i)

theorem height_op [DecidableEq K] (o : Arith) {x y : K} (hx : height g x ≤ b)
    (hy : height g y ≤ c) : height g (o.eval x y) ≤ b+c+3 := by
  obtain ⟨d,hd⟩ := Fits.of_height hx
  obtain ⟨e,he⟩ := Fits.of_height hy
  have h1 := hd.scale he.1 he.2.1
  have h2 := he.scale hd.1 hd.2.1
  rw [mul_comm e d, Nat.add_comm c b] at h2
  cases o with
  | add => exact (h1.add h2).height_le
  | sub => exact (h1.sub h2).height_le
  | mul => exact (hd.mul he).height_le.trans (by omega)
  | div =>
    obtain ⟨_,hh⟩ := hd.div he
    have e : Arith.div.eval x y = x/y := by
      by_cases h : y = 0 <;> simp [Arith.eval,h]
    rw [e]
    exact hh.height_le.trans (by omega)

/-- One unit of static budget pays one operation and permits one copy
of the input height plus one in the bound. -/
def cap : {A B : Wire} → Code A B → ℕ
  | _, _, .arg => 1
  | _, _, .fst => 1
  | _, _, .snd => 1
  | _, _, .seq p q => cap p + cap q * (cap p + 1)
  | _, _, .keep p q => cap p + cap q * (cap p + 2)
  | _, _, .pair p q => cap p + cap q
  | _, _, .lit _ => 2
  | _, _, .op _ p q => cap p + cap q + 3
  | _, _, .isZero p => cap p + 1
  | _, _, .flag _ => 1
  | _, _, .cond t p q => cap t + 1 + (cap p + cap q)
  | _, _, .number _ => 1
  | _, _, .plus p q => cap p + cap q + 1
  | _, _, .minus p q => cap p + cap q + 1
  | _, _, .le p q => cap p + cap q + 1
  | _, _, @Code.addr _ _ _ _ => 1
  | _, _, .toNat p => cap p + 1
  | _, _, .bounded p _ => cap p + 2
  | _, _, .read p i => cap p + cap i + 1
  | _, _, @Code.write _ _ _ _ p i v => cap p + cap i + cap v + 1
  | _, _, @Code.tab _ _ _ _ f => ∑ i, (cap (f i) + 2)

def val [DecidableEq K] (p : Code A B) (x : A K) : B K := (p.run (fun _ => 0) x).val

structure Under (g : Gauge K) (b w : ℕ) (R : Run (A K)) : Prop where
  work : R.work ≤ w
  peak : R.peak ≤ w * (b+1)
  out : Low g (w*(b+1)) A R.val

theorem Under.meets [DecidableEq K] {p : Code A B} {x : A K}
    (h : Under (A := B) g b w (p.run (height g) x)) :
    Meets (p.run (height g) x) (val p x) w (w*(b+1)) :=
  ⟨(p.run_same _ _ x).1,h.work,h.peak⟩

theorem Under.mono {R : Run (A K)} (h : Under (A := A) g b w R) (he : w ≤ r) :
    Under (A := A) g b r R :=
  ⟨h.work.trans he,h.peak.trans (Nat.mul_le_mul_right _ he),
   h.out.mono (Nat.mul_le_mul_right _ he)⟩

theorem Under.bind {R : Run (A K)} {f : A K → Run (B K)}
    (h : Under (A := A) g b w R) (h' : Under (A := B) g b r (f R.val)) :
    Under (A := B) g b (w+r) (R.bind f) := by
  have hu : w*(b+1) ≤ (w+r)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  have hv : r*(b+1) ≤ (w+r)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  exact ⟨Nat.add_le_add h.work h'.work,max_le (h.peak.trans hu) (h'.peak.trans hv),h'.out.mono hv⟩

theorem Under.bindHigher {R : Run (A K)} {f : A K → Run (B K)}
    (h : Under (A := A) g b w R) (h' : Under (A := B) g c r (f R.val))
    {n : ℕ} (hn : c+1 ≤ n*(b+1)) (hn' : 1 ≤ n) :
    Under (A := B) g b (w+r*n) (R.bind f) := by
  apply h.bind
  have he : r*(c+1) ≤ r*n*(b+1) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn
  exact ⟨h'.work.trans (Nat.le_mul_of_pos_right r hn'),h'.peak.trans he,h'.out.mono he⟩

theorem Under.bind_arg {R : Run (A K)} {f : A K → Run (B K)}
    (h : Under (A := A) g b w R) (hw : (f R.val).work ≤ r)
    (hh : (f R.val).peak ≤ (w+r)*(b+1)) (ho : Low g ((w+r)*(b+1)) B (f R.val).val) :
    Under (A := B) g b (w+r) (R.bind f) := by
  exact ⟨Nat.add_le_add h.work hw,max_le
    (h.peak.trans (Nat.mul_le_mul_right _ (by omega))) hh,ho⟩


theorem Under.combine {R : Run (A K)} {S : Run (B K)} {f : A K → B K → Run (D K)}
    (h : Under (A := A) g b w R) (h' : Under (A := B) g b r S) {n : ℕ}
    (hw : (f R.val S.val).work ≤ n)
    (hh : (f R.val S.val).peak ≤ (w+r+n)*(b+1))
    (ho : Low g ((w+r+n)*(b+1)) D (f R.val S.val).val) :
    Under (A := D) g b (w+r+n) (R.bind (fun x => S.bind (f x))) := by
  have hu : w*(b+1) ≤ (w+r+n)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  have hv : r*(b+1) ≤ (w+r+n)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,max_le (h.peak.trans hu) (max_le (h'.peak.trans hv) hh),ho⟩
  simp only [bind_work,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add h.work h'.work) hw

theorem Under.combine3 {E : Wire} {R : Run (A K)} {S : Run (B K)} {T : Run (D K)}
    {f : A K → B K → D K → Run (E K)}
    (h : Under (A := A) g b w R) (h' : Under (A := B) g b r S)
    {n : ℕ} (h'' : Under (A := D) g b n T)
    (hw : (f R.val S.val T.val).work ≤ 1)
    (hh : (f R.val S.val T.val).peak ≤ (w+r+n+1)*(b+1))
    (ho : Low g ((w+r+n+1)*(b+1)) E (f R.val S.val T.val).val) :
    Under (A := E) g b (w+r+n+1) (R.bind (fun x => S.bind (fun y => T.bind (f x y)))) := by
  have hu : w*(b+1) ≤ (w+r+n+1)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  have hv : r*(b+1) ≤ (w+r+n+1)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  have ht : n*(b+1) ≤ (w+r+n+1)*(b+1) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,max_le (h.peak.trans hu)
    (max_le (h'.peak.trans hv) (max_le (h''.peak.trans ht) hh)),ho⟩
  simp only [bind_work,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.work h'.work) h''.work) hw

end Rank2.Internal
