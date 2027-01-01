import FastLDMI.PressAudit.Preserve
import FastLDMI.PressAudit.Installed

/-! A fused instance of Global.Press.core on a single strided column. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
abbrev Output (U W K : Type) := Column U W K × Head K

def observe [Zero K] (x : Output U W K) : Heavy.Signal U K := (x.1.view,unshift x.2)

variable [Field K] [DecidableEq K] [DecidableEq V] [DecidableEq H]
    [DecidableEq U] [DecidableEq W]

def start (D : Press.Layout V U) (δ : Bool) :=
  Pulse.test δ (fun _ => Pulse.ref D.archive) (fun _ => Pulse.ref D.live)

/-- The column handle and remapping are in scope throughout `Program.run`.
`keep` completes all its reads before changing the first matrix entry. -/
def core (D : Press.Layout V U) (k : V) (c : Program V H K) (special : List V)
    (η : V → K) (δ : Bool) (x : Column U W K) := do
  let p ← charge (start D δ)
  let z ← charge (Pulse.ref (fun i => events (x.gather p i)))
  let circuit ← charge (Pulse.ref c)
  let out ← circuit.run z
  let y ← charge (Pulse.fst out)
  let q ← charge (Pulse.snd out)
  let r ← charge (Pulse.read y k)
  let l ← charge (Pulse.ref special)
  let X ← keep D η δ x y r l
  let b ← charge (Pulse.join r q)
  charge (Pulse.join X b)

theorem core_ok (D : Press.Layout V U) (k : V) {c : Program V H K}
    {m : Heavy.Machine V K} (h : Operates c m)
    (η : V → K) (δ : Bool) (x : Column U W K) :
    denotes observe (core D k c m.special η δ x) =
      charge (Press.core D k m η δ x.view) := by
  rw [core,start,Press.core]
  apply denotes_then
  intro p
  apply local_ref
  apply local_ref
  apply denotes_bind (h _ _ (reads p x))
  intro u
  apply denotes_then
  intro y
  apply denotes_bind (g := wide) (q := Pulse.snd (signal u)) rfl
  intro q
  apply denotes_then
  intro r
  apply denotes_then
  intro l
  apply denotes_bind (keep_ok D η δ x y r l)
  intro X
  rfl

theorem core_separate (D : Press.Layout V U) (k : V) (c : Program V H K)
    (special : List V) (η : V → K) (δ : Bool) (x : Column U W K) :
    Preserves x (core D k c special η δ x).value.1 := by
  let p := (start D δ).val
  let u := (c.run (fun i => events (x.gather p i))).value
  exact kept D η δ x u.1 (u.1 k) special

omit [DecidableEq K] [DecidableEq V] [DecidableEq H] [DecidableEq W] in
theorem core_outside (D : Press.Layout V U) (k : V) (m : Heavy.Machine V K)
    (η : V → K) (δ : Bool) (x : U → K) (i : U) (h : i ∉ D.keys m) :
    (Press.core D k m η δ x).val.1 i = x i := by
  have e : (Press.core D k m η δ x).val.1 = Press.vectorAt D k m η δ x := by
    cases δ <;> rfl
  rw [e]
  apply untouched
  intro t a
  exact ⟨fun b => h (List.mem_flatMap.mpr ⟨t,a,by simp [b]⟩),
    fun b => h (List.mem_flatMap.mpr ⟨t,a,by simp [b]⟩)⟩

end
end FastLDMI.PressAudit
