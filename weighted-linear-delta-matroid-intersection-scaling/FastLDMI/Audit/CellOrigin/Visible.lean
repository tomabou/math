import FastLDMI.Audit.CellOrigin.Counters
import FastLDMI.Audit.CellOrigin.Slots
import FastLDMI.Tier.Visible.Scan

/-!
# The entire visible pass consumes a private grid

This includes the actual large- and marked-component tests. Only those
iterations selected by the original two tests execute the counter loops.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin.Counters
open Tier Tier.Traverse Tier.Stream Tier.Focus Pulse Isolated

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

def check (b : Bool) (f g : Unit → Trace A) : Trace A :=
  let z := if b then f () else g ()
  ⟨z.val,.single .load :: .single .branch :: z.items⟩

theorem check_fits (b : Bool) {f g : Unit → Trace A} {p q : Unit → Pulse A}
    (e : Fits (f ()) (p ())) (h : Fits (g ()) (q ())) :
    Fits (check b f g) (Pulse.test b p q) := by
  cases b
  · change (g ()).val = (q ()).val ∧
      1+(1+(g ()).time) ≤ 2+(q ()).time
    exact ⟨h.1,by have := h.2; omega⟩
  · change (f ()).val = (p ()).val ∧
      1+(1+(f ()).time) ≤ 2+(p ()).time
    exact ⟨e.1,by have := e.2; omega⟩

def descend (p : Fin k → A → Trace A) : (j : ℕ) → j ≤ k → A → Trace A
  | 0,_,x => do
    let _ ← paid (ref 0)
    paid (ref x)
  | j+1,h,x => do
    let v ← paid (minus (j+1) 1)
    let i ← paid (ref (⟨j,h⟩ : Fin k))
    let y ← p i x
    let _ ← paid (ref v)
    descend p j (Nat.le_of_succ_le h) y

theorem descend_fits {p : Fin k → A → Trace A} {q : Fin k → A → Pulse A}
    (b : ∀ i x, Fits (p i x) (q i x)) (j : ℕ) (h : j ≤ k) (x : A) :
    Fits (descend p j h x) (Pass.descend q j h x) := by
  induction j generalizing x with
  | zero =>
    rw [descend,Pass.descend]
    exact Fits.seq (lifted _) fun _ => lifted _
  | succ j ih =>
    rw [descend,Pass.descend]
    apply Fits.seq (lifted _); intro v
    apply Fits.seq (lifted _); intro i
    apply Fits.seq (b _ _); intro y
    apply Fits.seq (lifted _); intro _
    exact ih _ y

def visit (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → A → Trace A)
    (i : Fin k) (w : A) := do
  let s ← paid (Pulse.read F i)
  let b ← paid (testBig r t s)
  check b (fun _ => paid (ref w)) fun _ => do
    let d ← paid (Pass.present r e D s)
    let v ← paid (Pulse.xor true d)
    check v (fun _ => p i s w) (fun _ => paid (ref w))

omit [Field K] in
theorem visit_fits (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) {p : Fin k → Traverse.Entry V K → A → Trace A}
    {q : Fin k → Traverse.Entry V K → A → Pulse A} (h : ∀ i s w, Fits (p i s w) (q i s w))
    (i : Fin k) (x : A) :
    Fits (visit t r e D F p i x) (Pass.visit true t r e D F q i x) := by
  unfold visit Pass.visit
  apply Fits.seq (lifted _); intro s
  apply Fits.seq (lifted _); intro b
  apply check_fits b (lifted _)
  apply Fits.seq (lifted _); intro d
  apply Fits.seq (lifted _); intro v
  exact check_fits v (h _ _ _) (lifted _)

variable [DecidableEq K]

def reveal (F : Jobs V K k) (e : V ≃ Fin m) (D : Finset (Fin m))
    (i : Fin k) (s : Traverse.Entry V K) (G : Square K m k) := do
  let u ← paid (other k i)
  let v ← paid (other m u)
  let X ← clear v G
  paid (Tier.Small.quiet e s u (Visible.neighbor F D s) X)

theorem reveal_fits (F : Jobs V K k) (e : V ≃ Fin m) (D : Finset (Fin m))
    (i : Fin k) (s : Traverse.Entry V K) (G : Square K m k) :
    Fits (reveal F e D i s G) (Visible.reveal F e D i s G) := by
  unfold reveal Visible.reveal
  apply Fits.seq (lifted _); intro u
  apply Fits.seq (lifted _); intro v
  apply Fits.seq (clear_fits _ _); intro X
  exact lifted _

def scan (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (G : Square K m k) := do
  let B ← paid (Visible.duplicate G)
  descend (visit t r e D F (reveal F e D)) k le_rfl B

theorem scan_fits (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (G : Square K m k) :
    Dense (Emit.ordinal (GridSize m k)) (Visible.duplicate G) ∧
    Fits (scan t r e D F G) (Visible.scan t r e D F G) := by
  refine ⟨fill_dense _ _,?_⟩
  unfold scan Visible.scan Pass.run
  apply Fits.seq (lifted _); intro B
  exact descend_fits (visit_fits t r e D F (reveal_fits F e D)) _ _ B

end
end FastLDMI.Audit.CellOrigin.Counters
