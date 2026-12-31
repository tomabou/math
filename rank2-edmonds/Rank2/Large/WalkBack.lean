import Rank2.Large.Focus

/-! From a failed compact test, either report the trace or pass a
new compact witness to the previous level. The actual matrix row
lives on the original labels between successive calls. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter

variable {d m a b h c s l n w H G : ℕ} {I J K O T U : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {i : Fin m} {z : Fin d → K}
  {Z : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K} {A : Matrix Unit (Line m) K}
  {X : Matrix (Line (p.group i).card) U K} {r : U → Option (Fin m)}
  {u : LevelKernels d m a s T} {t : List (Fin m)}

abbrev Old (α : Site m I J) := Both α.Frame (LineRow m)
abbrev TestIn (α : Site m I J) (d k : ℕ) (U : Type) := Both α.Old (Input d k U)
abbrev TestOut (α : Site m I J) (k : ℕ) := Both α.Old (LineRow k)

def reply (k : Scheme n w H G) (α : Site m I J) (p : Zones (Fin m)) (i : Fin m)
    (t : List (Fin m)) (r : U → Option (Fin m)) (v : Option U) :
    Flow (α.TestOut (p.group i).card) (LineRow m) (Answer m) :=
  match v with
  | none => .exec (.seq .fst .snd) .pass
  | some j =>
    match r j with
    | none => .exec (.seq .fst .snd) (.found (i::t))
    | some q => .exec (.seq (.pair (.seq .fst .fst) .snd) (carry k α (p.group i) (p.group q)))
        (.seeking q (i::t))

def walkBack (k : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (p : Zones (Fin m)) (i : Fin m) (t : List (Fin m)) (r : U → Option (Fin m)) :
    Flow (α.TestIn d (p.group i).card U) (LineRow m) (Answer m) :=
  ((report u.tester u.compact).right _).bind (reply k α p i t r)

def stepWork (u : LevelKernels d m a s T) (w : ℕ) :=
  Reporter.work u.r u.n u.w u.wide + carryWork m w

def rowStep (u : LevelKernels d m a s T) (n H G b h : ℕ) :=
  Row.increment u.n (imageB u.n u.H u.D (Reporter.base u.P d b (roof n H G h 21) u.n u.wide)) +
    Row.increment n (roof n H G h 22)

def stepPeak (u : LevelKernels d m a s T) (n H G b h c : ℕ) :=
  Reporter.upper u.P d b (roof n H G h 21) u.n u.wide u.H u.D c +
    carryPeak n H G h (c + rowStep u n H G b h)

def startAt (x : Snapshot α K) (A : Matrix Unit (Line m) K) (i : Fin m)
    (p : Zones (Fin m)) (z : Fin d → K) (X : Matrix (Line (p.group i).card) U K) :
    α.TestIn d (p.group i).card U K :=
  ((x.frame,A),A*(axis K (p.group i))ᵀ,z,localM (p.group i) x.center,X)

set_option maxHeartbeats 600000 in

omit [Online.Address O] [Online.Address T] in
theorem walkBack_ok (k : Scheme n w H G) (u : LevelKernels d m a s T)
    (hs : Reach.Structure) (hz : Stage.Alphabet g b z)
    (hp : Survey a p e x.center Z L) (hf : Focus p L x.center e.rhs Z i t A)
    (hc : Sourced p (p.group i) x.center e.rhs Z X r)
    (hx : x.Ready g h n) (ha : Row.Short g c A)
    (h₁ : Small g (roof n H G h 21) (localM (p.group i) x.center))
    (h₂ : Small g (roof n H G h 21) X)
    (hn : a*2 ≤ n) (hu : Fintype.card U ≤ u.wide) (ht : t.length ≤ l) :
    ∃ B o, Backed p L x.center e.rhs Z B o ∧ Priced g (l+1) (c + rowStep u n H G b h) B o ∧
      Flow.Holds (walkBack k u α p i t r) (height g) (startAt x A i p z X) B o
        (stepWork u w) (stepPeak u n H G b h c) := by
  have hm : (p.group i).card ≤ m := (card_le_univ _).trans (Fintype.card_fin _).le
  have hh : (p.group i).card*2 ≤ u.n :=
    (Nat.mul_le_mul_right _ (hp.valid.size i)).trans u.hi
  obtain ⟨j,y,hr,hy,hshort,hw⟩ := report_ok u.tester u.compact hz hm h₁ h₂
    (ha.restrict _) hh u.lo hu (hf.local hc)
  have hw' := hw.right (C := α.Old) (x.frame,A)
  let V := picked A (p.group i) x.center y
  let Y : α.TestOut (p.group i).card K := ((x.frame,A),V)
  have hl : (i::t).length ≤ l+1 := Nat.succ_le_succ ht
  unfold walkBack
  cases he : r j with
  | none =>
    have hh : Reads g (Code.seq .fst .snd : Code (α.TestOut (p.group i).card) _) Y A 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨A,.found (i::t),hf.found hc hr hy he,hl,
      Flow.Holds.weaken (Flow.Holds.bind hw' (w' := 0) (b' := 0) ?_) ?_ ?_⟩
    · simp only [reply,he]
      exact Flow.exec_spec hh _
    · unfold stepWork; omega
    · unfold stepPeak; omega
  | some q =>
    have hg := line_bound hp.valid hn i
    have hd := line_bound hp.valid hn q
    have ht : Row.Short g (c + rowStep u n H G b h) V := hshort.mono
      (by unfold rowStep rowB; omega)
    obtain ⟨hs',h₃⟩ := carry_ok k hx hg hd ht
    obtain ⟨hs'',_⟩ := carry_ok k hx hg hd hshort
    have hv : Meets ((Code.pair (.seq .fst .fst) .snd :
        Code (α.TestOut (p.group i).card) (α.Carry (p.group i))).run (height g) Y)
        (x.frame,V) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨_,.seeking q (i::t),hf.seeking hp.valid hc hr hy he hs hp.separate,
      ⟨hl,hs''.mono (by unfold rowStep rowB; omega)⟩,
      Flow.Holds.weaken (Flow.Holds.bind hw' (w' := 0+carryWork m w)
        (b' := max 0 (carryPeak n H G h (c + rowStep u n H G b h))) ?_) ?_ ?_⟩
    · simp only [reply,he]
      exact Flow.exec_spec (seq_meets hv h₃) _
    · unfold stepWork; omega
    · unfold stepPeak; omega

end Rank2.Large.Site
