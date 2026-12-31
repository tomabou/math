import Rank2.Internal.AuditGrow

/-! One charged transition of a forest sweep. A single linear scan
finds an unfinished row. Its outgoing neighbours and the corresponding
new parent pointers are tabulated by one more linear pass. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut
open scoped Classical

abbrev Input (m : ℕ) := Both (Edges m) (Both (Cut.Mask m) (Cut.Mask m))
abbrev State (m : ℕ) := Both (Cut.Mask m) (Both (Cut.Mask m) (Track m))
abbrev Board (m : ℕ) := Both (Input m) (State m)
abbrev View (m : ℕ) := Both (Board m) (Scc.Best m)

variable {m w h : ℕ} {E : Relation m} {A X V D : Set (Fin m)}
  {p : Parent m} {x o : Fin m} {b : Bool}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def input (E : Relation m) (V A : Set (Fin m)) : Input m K :=
  (Scc.bits E,included V,included A)
def state (X D : Set (Fin m)) (p : Parent m) : State m K :=
  (included X,included D,p)
def view (E : Relation m) (V A X D : Set (Fin m)) (p : Parent m)
    (b : Bool) (x : Fin m) : View m K :=
  ((input E V A,state X D p),b,x)

def choose {B : Wire} (o : Fin m) (test : Fin m → Code B Flag) : Code B (Scc.Best m) :=
  Frag.seek test (fun i => .pair (.flag true) (.addr i)) (.pair (.flag false) (.addr o))

def Finds (T : Fin m → Prop) (b : Bool) (x : Fin m) :=
  (b = true → T x) ∧ (b = false → ∀ i, ¬T i)

theorem choose_ok {B : Wire} {t : B K} {test : Fin m → Code B Flag} {T : Fin m → Prop}
    (o : Fin m) (ht : ∀ i, Tests g (test i) t (T i) w h) :
    ∃ b x, Finds T b x ∧ Cost g (choose o test) t (b,x) (m*(w+1)+2) h := by
  have hp (b : Bool) (i : Fin m) :
      Cost g (.pair (.flag b) (.addr i)) t (b,i) 2 h :=
    ((Cost.flag g t b).pair (Cost.addr g t i)).weaken le_rfl (Nat.zero_le _)
  have hc := Yields.seek (R := fun y : Scc.Best m K => Finds T y.1 y.2) ht
    (fun i hi => ⟨_,hp true i,by simp [Finds,hi]⟩)
    (fun he => ⟨_,hp false o,by simp [Finds,he]⟩)
  rw [Fintype.card_fin] at hc
  obtain ⟨⟨b,x⟩,hv,hu⟩ := hc
  exact ⟨b,x,hu,hv⟩

def pick (o : Fin m) : Code (Board m) (Scc.Best m) :=
  choose o fun i =>
    Frag.both (.atIdx (.seq .snd .fst) i) (Frag.opposite (.atIdx (.seq (.seq .snd .snd) .fst) i))

theorem pick_ok (g : Gauge K) (o : Fin m) (E : Relation m) (V A X D : Set (Fin m))
    (p : Parent m) :
    ∃ b x, Finds (fun i => i ∈ X \ D) b x ∧
      Cost g (pick o) (input E V A,state X D p) (b,x) (m*9+2) 0 := by
  have hh := Peek.snd (A := Input m) (B := State m) g (input E V A) (state X D p)
  exact choose_ok (w := 8) o (fun i => (at_mask (hh.left.cost (low_mask g X)) i).both
    (at_mask (hh.right.left.cost (low_mask g D)) i).opposite)

def fresh (i : Fin m) : Code (View m) Flag :=
  let raw : Code (View m) (Input m) := .seq .fst .fst
  let E := raw.seq .fst
  let V := (raw.seq .snd).seq .fst
  let X : Code (View m) (Cut.Mask m) := .seq (.seq .fst .snd) .fst
  let u : Code (View m) (AddrV m) := .seq .snd .snd
  Frag.both (V.atIdx i) (Frag.both (Frag.opposite (X.atIdx i)) ((E.read u).atIdx i))

theorem fresh_ok (g : Gauge K) (E : Relation m) (V A X D : Set (Fin m))
    (p : Parent m) (b : Bool) (x i : Fin m) :
    Tests g (fresh i) (view E V A X D p b x) (i ∈ visits E V X x) 13 0 := by
  have hl := Peek.fst (A := Board m) (B := Scc.Best m) g
    (input E V A,state X D p) (b,x)
  have hr := Peek.snd (A := Board m) (B := Scc.Best m) g
    (input E V A,state X D p) (b,x)
  have hE := hl.left.left.cost (h := 0) (fun _ _ => trivial)
  have hx := hr.right.cost (h := 0) trivial
  exact (at_mask (hl.left.right.left.cost (low_mask g V)) i).both
    ((at_mask (hl.right.left.cost (low_mask g X)) i).opposite.both
      (Tests.make ((hE.read hx).get i) (mem_included {j | E x j} i)))

def update (m : ℕ) : Code (View m) (State m) :=
  let recd : Code (View m) (State m) := .seq .fst .snd
  let X := recd.seq .fst
  let D := (recd.seq .snd).seq .fst
  let p := (recd.seq .snd).seq .snd
  let u : Code (View m) (AddrV m) := .seq .snd .snd
  .pair (.tab (fun i => Frag.either (X.atIdx i) (fresh i)))
    (.pair (.write D u (.flag true)) (.tab (fun i => .cond (fresh i) u (p.atIdx i))))

theorem update_ok (g : Gauge K) (E : Relation m) (V A X D : Set (Fin m))
    (p : Parent m) (b : Bool) (x : Fin m) :
    Cost g (update m) (view E V A X D p b x)
      (state (X ∪ visits E V X x) (insert x D) (write p x (visits E V X x))) (m*37+2) 0 := by
  let v := view (K := K) E V A X D p b x
  have hl := Peek.fst (A := Board m) (B := Scc.Best m) g
    (input E V A,state X D p) (b,x)
  have hr := Peek.snd (A := Board m) (B := Scc.Best m) g
    (input E V A,state X D p) (b,x)
  have hx := hr.right.cost (h := 0) trivial
  have hp := hl.right.right.right.cost (low_track g p)
  have ht := fresh_ok g E V A X D p b x
  have hd := (hl.right.right.left.cost (low_mask g D)).set hx (Cost.flag g (A := View m) v true)
  change Cost (A := View m) (B := Cut.Mask m) g _ _ (Function.update (included D) x true) _ _ at hd
  rw [write_mask] at hd
  have hu := tab_mask (S := X ∪ visits E V X x) fun i =>
    (at_mask (hl.right.left.cost (low_mask g X)) i).either (ht i)
  have hv := tab_track (f := write p x (visits E V X x)) fun i => (ht i).choose
    (fun h => by rw [write,ite_eq_left h]; exact hx.weaken (W := 2) (by decide) le_rfl)
    (fun h => by rw [write,ite_eq_right h]; exact hp.get i)
  exact (hu.pair (hd.pair hv)).weaken (by omega) le_rfl

end Rank2.Audit.Grow
