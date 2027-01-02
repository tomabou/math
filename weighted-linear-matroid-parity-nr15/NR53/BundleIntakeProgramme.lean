import NR53.BundleIntakeCost
import NR53.BundleQueryTotal
import NR53.BundleAddCost
import NR53.BundleArrivalOpen
import NR53.BundleLapName

/-! A uniform interface for a paid admission and a complete physical route. The mode bit distinguishes an opening from the final grant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}

section

abbrev Request (F : Type) :=
  (Data F × Splice.Settings F) × (Plate F × ℕ) × (Directory × Pause F) ×
    (ℕ × Ids) × ShiftSource F × ℕ × Mem Bool

def request (a : Data F) (h : Splice.Settings F) (v : Plate F) (ℓ : ℕ)
    (b : Directory) (z : Pause F) (n : ℕ) (d : Ids) (s : ShiftSource F) (i : ℕ) (y : Mem Bool) :
    Request F := ((dropGrid a,h),(v,ℓ),(b,z),(n,d),s,i,y)

def selectedFlags (op : Bool) (y : Mem Bool) := if op then y else fun _ => false

def prepare (op : Bool) (a : Data F) (h : Splice.Settings F) (b : Directory)
    (z : Pause F) (i : ℕ) (y : Mem Bool) (d : Ids) :=
  if op then openingLine a h b z i y d else finalLine a h z d

def returnTo (op : Bool) (a : Data F) (s : ShiftSource F)
    (y : LineUp F) (z : Pause F) (i : ℕ) : Pause F :=
  if op then renameOutput a s y z.1.1.1.2.1 i else idlePart y

structure Grant (F : Type) [Field F] [DecidableEq F] (op : Bool) where
  a : Data F
  h : Splice.Settings F
  dir : Directory
  v : Plate F
  dim : ℕ
  count : ℕ
  start : Pause F
  axis : ℕ
  lit : Mem Bool
  extra : ShiftSource F
  ids : Ids
  out : LineUp F
  len : ℕ
  time : ℕ
  edits : ℕ
  trace : let f := prepare op a h dir start axis lit ids
          Route a dir h f.1.1 f out len time edits
  numerical : a.2.2.1 = shine dim v
  high : 1 ≤ h.1.2.2.2.2
  safe : len ≤ maxTrips a h (prepare op a h dir start axis lit ids) count

namespace Grant
variable {op : Bool}

def before (z : Grant F op) :=
  request z.a z.h z.v z.dim z.dir z.start z.count z.ids z.extra z.axis z.lit
def result (z : Grant F op) := returnTo op z.a z.extra z.out z.start z.axis
def raw (z : Grant F op) := prepare op z.a z.h z.dir z.start z.axis z.lit z.ids
def bill (z : Grant F op) := intakePrice z.start z.raw z.h z.dim (selectedFlags op z.lit)
  z.ids z.time z.edits

theorem first_time (z : Grant F op) : (lineTime z.h z.raw z.dim z.time z.edits:ℝ)+1 ≤ z.bill :=
  by exact_mod_cast (Nat.le_add_right (lineTime z.h z.raw z.dim z.time z.edits + 1)
      (loadPrice z.start z.h z.dim (selectedFlags op z.lit) z.ids))

theorem floor (z : Grant F op) :
    loadPrice z.start z.h z.dim (selectedFlags op z.lit) z.ids ≤ z.bill :=
  Nat.le_add_left ..

end Grant

end

/-! Build the physical line directly from a short list; single-scalar agenda initialization suffices. -/
theorem paid_sparse {W : I → OrderTree.Log.Marks}
    (p : Paid F x U T) (m : Paid F x W T) (l : Paid F x A₁ T)
    (s : Paid F x A₂ T) (g : Budget T) :
    Paid F x (fun i => sparseLine (U i) (W i) (A₁ i) (A₂ i)) T :=
  (p.pair m).pair (((fixed_nil.pair (Fixed.bit false).empty).paid x g).pair (l.pair s))

theorem paid_openingLine (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x ZZ T)
    (r : Paid F x V T) (w : Paid F x ℓ T) (j : Paid F x J T)
    (q : Paid F x B₀ T) (m : Paid F x M T) (y : Paid F x Z T) (d : Paid F x D T)
    (g : Budget T) (a : ∀ i, (access (ZZ i).1.1.1.1.1:ℝ) ≤ T i)
    (c : ∀ i, ((D i).1:ℝ) ≤ T i)
    (e : ∀ i, (costList (ZZ i).1.1 (ZZ i).1.2.1 (M i) (ℓ i) (Z i) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => openingLine (B i) (M i) (B₀ i) (ZZ i) (J i) (Z i) (D i)) T := by
  have t := paid_withdraw u.fst.fst j a
  have v := paid_openingMail h b t r w u.fst.snd.fst m y d g e
  exact paid_sparse t u.fst.snd v (paid_enroll q u.snd d g c) g

theorem paid_finalLine (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x ZZ T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (m : Paid F x M T) (d : Paid F x D T) (g : Budget T)
    (e : ∀ i, (costList (ZZ i).1.1 (ZZ i).1.2.1 (M i) (ℓ i) (fun _ => false) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => finalLine (B i) (M i) (ZZ i) (D i)) T :=
  paid_sparse u.fst.fst u.fst.snd (paid_finalMail h b u.fst.fst r w u.fst.snd.fst m d g e)
    u.snd g

/-! Prepare the complete input to the compressed loop from the physical request. -/
namespace Grant
variable {op : Bool}

theorem budget : Budget (fun z : Grant F op => (z.bill:ℝ)) := by
  intro z
  have r := (price_parts z.start z.h z.dim (selectedFlags op z.lit) z.ids).1
  rw [← Nat.cast_one]
  exact Nat.cast_le.mpr (r.trans z.floor)

set_option maxHeartbeats 850000 in
theorem paid_raw :
    Paid F (before (F:=F) (op:=op)) raw (fun z => (z.bill:ℝ)) := by
  cases op
  · have p := Paid.input (F:=F) (a:=before (F:=F) (op:=false)) (T:=fun z => (z.bill:ℝ))
    exact paid_finalLine (B:=a) numerical p.fst.fst p.snd.snd.fst.snd
      p.snd.fst.fst p.snd.fst.snd p.fst.snd p.snd.snd.snd.fst.snd budget
      (fun z => Nat.cast_le.mpr ((price_parts z.start z.h z.dim (selectedFlags false z.lit)
        z.ids).2.2.2.trans z.floor))
  have p := Paid.input (F:=F) (a:=before (F:=F) (op:=true)) (T:=fun z => (z.bill:ℝ))
  have u (z : Grant F true) := price_parts z.start z.h z.dim (selectedFlags true z.lit) z.ids
  have t := p.snd.snd.snd.snd
  exact paid_openingLine (B:=a) numerical p.fst.fst p.snd.snd.fst.snd
    p.snd.fst.fst p.snd.fst.snd t.snd.fst p.snd.snd.fst.fst p.fst.snd t.snd.snd
    p.snd.snd.snd.fst.snd budget (fun z => Nat.cast_le.mpr ((u z).2.1.trans z.floor))
    (fun z => Nat.cast_le.mpr ((u z).2.2.1.trans z.floor))
    (fun z => Nat.cast_le.mpr ((u z).2.2.2.trans z.floor))

theorem paid_input :
    Paid F (before (F:=F) (op:=op))
      (fun z => parcel z.a z.dir z.h z.v z.dim z.raw z.count) (fun z => (z.bill:ℝ)) := by
  have p := Paid.input (F:=F) (a:=before (F:=F) (op:=op)) (T:=fun z => (z.bill:ℝ))
  exact (((p.fst.pair p.snd.fst).pair paid_raw).pair p.snd.snd.snd.fst.fst).pair
    p.snd.snd.fst.fst

end Grant

/-! A deterministic code for either mode with the result and complete running time taken from the same call. -/
section

namespace Grant
variable {op : Bool}

set_option maxHeartbeats 850000 in
theorem paid :
    Paid F (before (F:=F) (op:=op)) result (fun z => (z.bill:ℝ)) := by
  cases op
  · have e := paid_route (F:=F) (I:=Grant F false)
      (B:=a) (B₀:=dir) (M:=h) (E₁:=raw) (E₂:=out)
      (L₁:=len) (R₁:=time) (R₂:=edits) (V:=v) (ℓ:=dim) (N:=count)
      trace numerical high safe
    exact paid_input.seq (e.mono first_time)
  have p := Paid.input (F:=F) (a:=before (F:=F) (op:=true)) (T:=fun z => (z.bill:ℝ))
  have u := p.snd.snd.snd.snd
  exact paid_named (F:=F) (I:=Grant F true)
    (B:=a) (B₀:=dir) (M:=h) (E₁:=raw) (E₂:=out)
    (L₁:=len) (R₁:=time) (R₂:=edits) (V:=v) (ℓ:=dim) (N:=count)
    (D₀:=extra) (J:=axis) trace numerical high safe paid_input u.fst u.snd.fst first_time

end Grant

theorem grant_program (F : Type) [Field F] [DecidableEq F] (op : Bool) :
    ∃ (p : Code F (Request F) (Pause F)) (C : ℕ),
      ∀ {a : Data F} {h : Splice.Settings F} {v : Plate F} {ℓ : ℕ}
        {b : Directory} {z : Pause F} {n : ℕ} {d : Ids} {s : ShiftSource F} {i : ℕ}
        {y : Mem Bool} {f' : LineUp F} {l t j : ℕ},
      let f := prepare op a h b z i y d
      Route a b h f.1.1 f f' l t j → a.2.2.1 = shine ℓ v → 1 ≤ h.1.2.2.2.2 →
      l ≤ maxTrips a h f n →
      let r := p.run (request a h v ℓ b z n d s i y)
      r.1 = returnTo op a s f' z i ∧
      r.2 ≤ C * intakePrice z f h ℓ (selectedFlags op y) d t j := by
  obtain ⟨p,C,e⟩ := Grant.paid (F:=F) (op:=op)
  refine ⟨p,C,?_⟩
  intro a h v ℓ b z n d s i y f' l t j f run m u g
  let w : Grant F op := ⟨a,h,b,v,ℓ,n,z,i,y,s,d,f',l,t,j,run,m,u,g⟩
  exact ⟨(e w).1,by exact_mod_cast (show ((p.run w.before).2:ℝ) ≤ (C:ℝ)*w.bill from (e w).2)⟩

end

/-! New nonempty lists in a fan are at distance at most two from the distinguished slot. -/
section
open Finset
variable {q₂ : Index} {u₂ : ℕ → ℕ × ℕ}

def Ripple (q : Index) (i : ℕ) :=
  nearby q 0 i ∨ ∃ j, nearby q 0 j ∧ nearby q j i

structure Evolves (q q' : Index) : Prop where
  more : ∃ t, More q q' t
  support : Good q → ∀ i, 0 < degree q' i → 0 < degree q i ∨ Ripple q' i

theorem Evolves.refl (q : Index) : Evolves q q :=
  ⟨⟨_, More.refl _⟩,fun _ _ h => .inl h⟩

theorem Evolves.trans (e : Evolves q q₁) (v : Evolves q₁ q₂) : Evolves q q₂ := by
  obtain ⟨_,s⟩ := e.more
  obtain ⟨_,t⟩ := v.more
  refine ⟨⟨_,s.trans t⟩,?_⟩
  intro g i hi
  rcases v.support (s.good g) i hi with h|h
  · rcases e.support g i h with h'|h'|⟨j,d',l'⟩
    · exact .inl h'
    · exact .inr (.inl (t.keep _ _ (s.good g) h'))
    · exact .inr (.inr ⟨j,t.keep _ _ (s.good g) d',t.keep _ _ (s.good g) l'⟩)
  · exact .inr h

theorem spread_support (v : 0 < degree (spread q u₂ n) i) :
    0 < degree q i ∨ ∃ j < n, (u₂ j).1 = i ∨ (u₂ j).2 = i := by
  induction n with
  | zero => exact .inl v
  | succ n ih =>
    by_cases e : (u₂ n).1 = i ∨ (u₂ n).2 = i
    · exact .inr ⟨n,Nat.lt_succ_self n,e⟩
    push Not at e
    change 0 < degree (add (spread q u₂ n) (u₂ n).1 (u₂ n).2) i at v
    simp only [degree,add,one,store_other _ _ (Ne.symm e.2),store_other _ _ (Ne.symm e.1)] at v
    rcases ih v with d'|⟨j,g,h⟩
    · exact .inl d'
    · exact .inr ⟨j,Nat.lt_succ_of_lt g,h⟩

theorem evolves_admit (c : Config F) (q : Index) (j : ℕ) : Evolves q (allowEntry c q j) := by
  refine ⟨⟨_,admit_more ..⟩,?_⟩
  intro g i
  unfold allowEntry
  split
  · exact Or.inl
  intro v
  rcases spread_support v with h|⟨k,b,h|h⟩
  · exact .inl h
  · change j+1 = i at h
    subst i
    exact .inr (.inl (fan_zero g).2)
  · change k = i at h
    subst i
    exact .inr (.inr ⟨j+1,(fan_zero g).2,(fan_hit g b).1⟩)

/-! Track this property through every compressed or uncompressed pass. -/
theorem hop_evolves (z : Hop a h f f' t j) : Evolves f.1.2.1 f'.1.2.1 := by
  cases z with
  | ring | drop => exact .refl _
  | accept => exact evolves_admit h.1.2 _ (keyOf f)

theorem Step.evolves (r : Step a b h f f' t j) : Evolves f.1.2.1 f'.1.2.1 := by
  obtain ⟨_,_,_,_,_,m,rfl,_⟩ := r
  have g := hop_evolves m
  exact g

theorem Route.evolves (r : Route a b h p f f' l t j) : Evolves f.1.2.1 f'.1.2.1 := by
  induction r with
  | stop => exact .refl _
  | take v _ ih => exact v.evolves.trans ih

theorem march_evolves (r : March a h f f' l t j) : Evolves f.1.2.1 f'.1.2.1 := by
  induction r with
  | stop => exact .refl _
  | take v _ ih => exact (hop_evolves v).trans ih

end

end NR53.Reserve.Bundle
