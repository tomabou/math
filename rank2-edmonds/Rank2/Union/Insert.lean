import Rank2.Internal.FuseBook
import Rank2.Index.Store

/-! One insertion with attribution and a potential on free roots. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
open Flat
variable {σ : Type} {g : Gauge K} {h : ℕ} {t : Ends m} {d : Change m}

namespace Book
open Large Large.Flow Code
open Internal (Cost Low)
variable {b b' b'' : Book m σ K} {r : Clause m σ}

def left (b : Book m σ K) : ℕ := b.flat.toRoute.roots.card

inductive Insert (b : Book m σ K) (r : Clause m σ) (c : K) : Book m σ K → Prop
  | skip (h : Must b.flat.In (r.ends.eqn c)) : Insert b r c b
  | take (d : Change m) (h : b.flat.Picked r.ends c d) : Insert b r c (b.put r c d)

theorem Insert.rep (hb : b.Sound g h) (hi : b.Insert r c b') :
    b'.flat.In v ↔ b.flat.In v ∧ (r.ends.eqn c).Holds v := by
  cases hi with
  | skip he => exact ⟨fun hv => ⟨hv,he _ hv⟩,And.left⟩
  | take _ hp => exact hp.rep hb.valid

theorem Insert.stay (hb : b.Sound g h) (hi : b.Insert r c b') :
    b'.left ≤ b.left := by
  cases hi with
  | skip => rfl
  | take _ hp => exact Nat.le_of_succ_le (le_of_eq (hb.valid.count hp))

theorem Insert.sound (hb : b.Sound g h) (hi : b.Insert r c b')
    (hc : height g c ≤ h) (hl : r.ends.link = true ↔ c ≠ 0) : b'.Sound g h := by
  cases hi with
  | skip => exact hb
  | take _ hp => exact hb.put hp hc hl

abbrev Input (m : ℕ) := Both (File m) Scalar

/- Auxiliary direct specification. The entry point below uses the
explicit comparisons and update sweep in Fuse.insert. -/
def write (s : Route m) (t : Ends m) (d : Change m) : Code (Input m) (File m) :=
  .pair (.seq (.pair (.seq .fst .fst) .snd) (patch s t d))
    (.write (.seq .fst .snd) (.addr d.i) .snd)

def one (a : Page m σ) (r : Clause m σ) (s : Bool) : Flow (Input m) (File m) (Page m σ) :=
  match Local.select a.route r.ends s with
  | none => exec .fst a
  | some d => exec (write a.route r.ends d)
      ⟨a.route.move d.i d.j d.off,Function.update a.recs d.i (some r)⟩

def enter (a : Page m σ) (r : Clause m σ) : Flow (Input m) (File m) (Page m σ) :=
  .test (.seq (.pair (.seq .fst .fst) .snd) (same r.ends)) (Fuse.insert a r true) (Fuse.insert a r false)

variable [DecidableEq K]

theorem read (hb : b.Sound g h) (c : K) :
    Cost g (.fst : Code (Input m) (File m)) (b.file,c) b.file 0 (tax m h) :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,fun i => (hb.width.low hb.valid i).trans (ticket _ _).1,
    fun i => (hb.low i).trans (ticket _ _).2.1⟩

theorem scalar (b : Book m σ K) (hc : height g c ≤ h) :
    Cost g (.snd : Code (Input m) Scalar) (b.file,c) c 0 (tax m h) :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hc.trans (ticket _ _).2.1⟩

theorem patch_ok (hb : b.Sound g h) (hr : Ready g h b.flat r.ends c) (d : Change m) :
    Cost g (write b.flat.toRoute r.ends d) (b.file,c) (b.put r c d).file (24*m+2) (tax m h) := by
  have ht := read hb c
  have hu := scalar b hr.coeff
  have hw := (ht.left.pair hu).seq (hr.change d)
  have hv := Keys.store ht.right ((Cost.addr g (A:=Input m) (b.file,c) d.i).weaken
    le_rfl (Nat.zero_le (tax m h))) hu
  exact (hw.pair hv).weaken (by omega) (by omega)

theorem one_ok (hb : b.Sound g h) (hr : Ready g h b.flat r.ends c)
    {s : Bool} (hs : b.flat.Checks r.ends c s) :
    ∃ b', b.Insert r c b' ∧ Holds (one b.page r s) (height g) (b.file,c) b'.file b'.page
      ((24*m+2)*(b.left-b'.left)) (tax m h) := by
  unfold one
  change ∃ _, _ ∧ Holds (match Local.select b.flat.toRoute r.ends s with
    | none => exec (.fst : Code (Input m) (File m)) b.page
    | some d => exec (write b.flat.toRoute r.ends d)
      ⟨b.flat.toRoute.move d.i d.j d.off,Function.update b.recs d.i (some r)⟩) _ _ _ _ _ _
  cases he : Local.select b.flat.toRoute r.ends s with
  | none =>
    exact ⟨b,.skip (hs.none hb.valid he),(exec_spec (read hb c).run _).weaken
      (Nat.zero_le _) le_rfl⟩
  | some d =>
    have hp := hs.some hb.valid he
    have hh : (b.put r c d).left + 1 = b.left := hb.valid.count hp
    refine ⟨_,.take d hp,(exec_spec (patch_ok hb hr d).run _).weaken ?_ le_rfl⟩
    rw [show b.left - (b.put r c d).left = 1 by omega,mul_one]

theorem inserted_ok (hb : b.Sound g h) (hr : Ready g h b.flat r.ends c)
    {s : Bool} (hs : b.flat.Checks r.ends c s) :
    ∃ b', b.Insert r c b' ∧ Holds (Fuse.insert b.page r s) (height g) (b.file,c) b'.file b'.page
      (24+(58*m+2)*(b.left-b'.left)) (tax m h) := by
  have hu := Fuse.decide_ok hr hs
  unfold Fuse.insert
  cases he : Local.select b.flat.toRoute r.ends s with
  | none =>
    rw [he] at hu
    exact ⟨b,.skip (hs.none hb.valid he),(hu.bind (f:=Fuse.commit b.page r)
      (exec_spec (read hb c).run _)).weaken (by omega) (by omega)⟩
  | some d =>
    rw [he] at hu
    have hp := hs.some hb.valid he
    have hh : (b.put r c d).left + 1 = b.left := hb.valid.count hp
    refine ⟨_,.take d hp,(hu.bind (f:=Fuse.commit b.page r) (Fuse.commit_ok hr d)).weaken
      ?_ (by omega)⟩
    rw [show b.left - (b.put r c d).left = 1 by omega,mul_one]

theorem enter_ok (hb : b.Sound g h) (hc : height g c ≤ h) (hl : r.ends.link = true ↔ c ≠ 0) :
    ∃ b', b.Insert r c b' ∧ Holds (enter b.page r) (height g) (b.file,c) b'.file b'.page
      (32+(58*m+2)*(b.left-b'.left)) (tax m h) := by
  have hr : Ready g h b.flat r.ends c := ⟨hb.valid,hb.width,hc,hl⟩
  obtain ⟨s,ht,hs⟩ := hr.test
  obtain ⟨b',hi,he⟩ := inserted_ok hb hr hs
  have hu := ((read hb c).left.pair (scalar b hc)).seq ht
  refine ⟨b',hi,(test_spec (b':=tax m h) (w':=24+(58*m+2)*(b.left-b'.left))
    hu.run (p:=Fuse.insert b.page r true) (q:=Fuse.insert b.page r false) ?_).weaken
    (by omega) (by omega)⟩
  cases s <;> exact he
end Book
end Rank2.Local
