import Rank2.Forest.Builder

/-! Continuation-based row insertion. The returned labels are fixed by
the tests on the inverse, and the normalized matrix lives on a fresh
row index type. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Builder
open Elim Code Run

abbrev Inner (A : Wire) (J U : Type) :=
  Both (Both A (Mat U J)) (Answer U J)

abbrev Next (A B : Wire) (I J : Type) :=
  (r : ℕ) → (Fin r ↪ J) → Code (Both A (Mat (I ⊕ Fin r) J)) B

variable {I J U K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype U]
    {A B : Wire} {g : Gauge K} {x : A K}
    {n w H s G h r v b : ℕ}
    {Y : Matrix I J K} {M Z : Matrix U J K} {P : Matrix J U K}
    {y : Bank A I J} {a : Bank A U J} {q : Fin r ↪ J}
    {p : Builder I J U} {f : Fin r ↪ U}
    {R : B K → Prop} {k : Next A B I J}

def original : Code (Inner A J U) A := .seq .fst .fst

def build (p : Builder I J U) (q : Fin r ↪ J) (y : Bank A I J) :
    Code (Inner A J U) (Mat (I ⊕ Fin r) J) :=
  .keep (normalized p q (Code.get (.seq .snd .snd)) (Code.get (.seq .fst .snd)))
    (finishCode p q (Bank.pull (.seq .fst original) y) (Code.get .snd))

def buildH (n H h : ℕ) := finishH n H h (normH n H h)

theorem build_expr (hp : Ready p n w H s G)
    (hy : Delivers g y x Y 4 h) (hz : Small g h Z) (hf : Pinned Z P f q) :
    Expr g (build p q y) ((x,Z),r,P) (append Y q (panel q P Z)) (60*w) (buildH n H h) := by
  have hr : r ≤ Fintype.card U := by simpa using Fintype.card_le_of_embedding f
  have ht := Pivot.small (show Pivot Z r P from ⟨f,q,hf⟩) hz hp.rowsM
  have hc : Reads g (Code.seq .snd .snd : Code (Inner A J U) _) ((x,Z),r,P)
      P 0 (invH n h) := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hd : Reads g (Code.seq .fst .snd : Code (Inner A J U) _) ((x,Z),r,P)
      Z 0 h := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have he := normalized_expr (q := q) hp (Delivers.read hd hz) (Delivers.read hc ht) hr
  have hx : Meets ((Code.seq .fst original :
      Code (Both (Inner A J U) (Mat (Fin r) J)) A).run
      (height g) (((x,Z),r,P),panel q P Z)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := finish_expr (q := q) hp ((hy.pull hx).weaken (by decide : 0+4 ≤ 4)
    (max_eq_right (Nat.zero_le _)).le)
    (Delivers.saved (A := Inner A J U) he.2 _) hr
  exact ⟨(keep_meets he.1 hw.1).weaken (by omega) (by unfold buildH finishH prodH; omega),hw.2⟩

variable [DecidableEq J] [DecidableEq U]

def resume (p : Builder I J U) (y : Bank A I J) (k : Next A B I J) :
    Thin.Observe (Both A (Mat U J)) B U J :=
  fun r q => .seq (.pair original (build p q y)) (k r q)

def extend (p : Builder I J U) (e : I → J) (y : Bank A I J) (a : Bank A U J)
    (k : Next A B I J) : Code A B :=
  .keep (first p e y a) (Thin.inspect p.solve .snd (resume p y k))

def extendH (n H s G h : ℕ) :=
  let t := firstH n H h
  t + limit s t G + buildH n H t

theorem extend_runs (e : I → J) (hp : Ready p n w H s G)
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 4 h)
    (hk : ∀ r (q : Fin r ↪ J) P (f : Fin r ↪ U), Pinned (clear e Y M) P f q →
      Runs g (k r q) (x,grow e Y M q P) R v b) :
    Runs g (extend p e y a k) x R (99*w+v) (max (extendH n H s G h) b) := by
  let Z := clear e Y M
  let t := firstH n H h
  have he := first_expr e hp hy ha
  have hd : Expr g (Code.snd (A := A) (B := Mat U J)) (x,Z) Z 0 t :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,he.2⟩
  have ht : h ≤ t := by unfold t firstH; omega
  have hu : Fintype.card J * Fintype.card U ≤ w := (Nat.mul_comm ..).le.trans hp.ui
  refine (Runs.after he.1 (Thin.inspect_runs (k := resume p y k)
    (v := 60*w+v) (b := max (buildH n H t) b) hp.solve hd ?_)).weaken
      (by unfold Thin.inspectW; omega) (by dsimp only [extendH,Thin.inspectH,t]; omega)
  intro r q P f hf
  have hb := build_expr hp (hy.weaken le_rfl ht) he.2 hf
  have hx : Meets ((original (A := A) (J := J) (U := U)).run (height g) ((x,Z),r,P)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨z,hz,hr⟩ := hk r q P f hf
  exact ⟨z,(seq_meets (pair_meets hx hb.1) hz).weaken (by omega) (by omega),hr⟩

theorem extend_normal [DecidableEq I] (e : I → J) (hp : Ready p n w H s G)
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 4 h)
    (hr : Reduced e Y) (hs : Source g b Y) (hm : Small g b M)
    {b' : ℕ} (hk : ∀ r (q : Fin r ↪ J) (D : Matrix (I ⊕ Fin r) J K),
      r ≤ Fintype.card U → Reduced (Sum.elim e q) D → Source g b D →
      Spans D Y → Spans D M → Runs g (k r q) (x,D) R v b') :
    Runs g (extend p e y a k) x R (99*w+v) (max (extendH n H s G h) b') := by
  refine extend_runs e hp hy ha ?_
  intro r q P f hf
  exact hk r q _ (by simpa using Fintype.card_le_of_embedding f)
    (grow_normal hr hf) (grow_source hs hm hf) append_top (fresh hf)

end Rank2.Forest.Space.Builder
