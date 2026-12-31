import Rank2.Internal.Stamp

/-! Stop as soon as a short obstruction is exposed. Otherwise
advance the state and run the continuation on the new certificate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Transfer Pencil
open Bridge (Twin)
open Bridge.Storage (free)
open Cut (AddrV)

abbrev Spots (m : ℕ) := Table (Fin 4) (AddrV m)
abbrev Signal (m : ℕ) := Both (Point m) (Spots m)
abbrev Tail (d m L : ℕ) := Code (Buffer d m L) (Signal m)

variable {m d L b h j w H w' : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C S R : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k x y l : Fin m} {Y : Twin m L K} {T : Ticket m} {f : Parents m} {n : Count}
    {F : Fast.Avoid d (Radar.size m) Radar.degree} {P : Polynomial ℕ}
    {u v : Bool} {i : Fin L} {q : Tail d m L}

def Alarm (A C : Mid m K) (c : Fin m → K) (k : Fin m) (e : Signal m K) :=
  ∃ S R, Resolves A (scales (amp e.1 c)) S ∧ Resolves C (scales e.1) R ∧
    Broken (advance A S) (advance C R) c⁻¹ k e.2

def Closes (g : Gauge K) (b h j : ℕ) (z : Fin d → K) (k : Fin m) (c : Fin m → K)
    (W : Cells m K) (T : Ticket m) (n : Count) (A C : Mid m K)
    (e : ℕ) (q : Tail d m L) (w H : ℕ) :=
  ∀ x, Next g b h j z k c W T n A C e x → Yields g q x (Alarm A C c k) w H

def send {D : Wire} (p : Code D (Buffer d m L)) (s : Fin 4 → SiteAddr D m) :
    Code D (Signal m) := .pair (pos p) (.tab s)

def reply (F : Fast.Avoid d (Radar.size m) Radar.degree) (i : Fin L) (u : Bool)
    (l : Fin m) (q : Tail d m L) : Code (Select d m L) (Signal m) :=
  .cond (Reads.check (left .fst) (.inr 0) pickY (site .fst) pickY pickY)
    (.cond (Reads.check (reader .fst) (.inr 1) pickX pickY pickX pickY)
      (.seq (accept F i u l) q) (send .fst ![pickX,pickY,pickX,pickY]))
    (send .fst ![pickY,pickY,pickY,pickY])

def turn (F : Fast.Avoid d (Radar.size m) Radar.degree) (i : Fin L) (u : Bool)
    (l : Fin m) (q : Tail d m L) : Tail d m L :=
  .keep (Plan.choose (scheme .arg) (reader .arg) u l) (reply F i u l q)

def replyW (m L w : ℕ) :=
  Reads.time (readW L) + (1+(Reads.time (normW L)+(1+(72+acceptW m L w))))

def turnW (m L w : ℕ) := Stride.time m (normW L) + replyW m L w

def turnH (m L b j : ℕ) (P : Polynomial ℕ) :=
  max j (max (Reads.high (readH L j))
    (max (Reads.high (normH L j)) (invokeH m L b j P)))

namespace Good

variable (hg : Good g b h j z k c W T f n A C Y S R)
include hg

theorem send_ok {D : Wire} {X : D K} {p : Code D (Buffer d m L)}
    {s : Fin 4 → SiteAddr D m} {a : Slots m} (hp : Peek g p X (pack z k c T f Y))
    (hs : Addresses g s X a)
    (ha : Broken (advance A S) (advance C R) c⁻¹ k a) :
    Yields g (send p s) X (Alarm A C c k) 72 j := by
  have hu := hp.right.right.left.left.cost (h := j)
    (fun i => (hg.records.lowU i).trans hg.records.sizes.2.1)
  have ht := Cost.table (I := Fin 4) (B := AddrV m) (p := s) (v := a) hs
  rw [Fintype.card_fin] at ht
  exact ⟨_,(hu.pair ht).weaken le_rfl (by simp),S,R,
    by change Resolves A (scales (amp Y.u c)) S; rw [← hg.records.scale]; exact hg.records.upper,hg.records.lower,ha⟩

theorem reply_ok (hm : Many K) (hf : Fast.Avoids F w P)
    (hi : free Y (i.val+1)) (hl : n u = l.val)
    (ha : Proposal (face (advance A S) k) u (scope T u l) (T.path u l) v x y)
    (hq : Closes g b h j z k c W T (Function.update n u (l.val+1)) A C i.val q w' H) :
    Yields g (reply F i u l q) (pack z k c T f Y,v,x,y) (Alarm A C c k)
      (replyW m L w+w') (max (turnH m L b j P) H) := by
  let U := max (turnH m L b j P) H
  have h₀ := Peek.fst (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)
  have h₁ := Peek.snd (A := Buffer d m L) (B := Stride.Result m)
    g (pack z k c T f Y) (v,x,y)
  have hx : At g pickX (pack z k c T f Y,v,x,y) x :=
    (h₁.right.left.cost (h := 0) trivial).weaken (by decide) le_rfl
  have hy : At g pickY (pack z k c T f Y,v,x,y) y :=
    (h₁.right.right.cost (h := 0) trivial).weaken (by decide) le_rfl
  have hx' := hg.pace.scope _ _ ha.1
  have hy' := hg.pace.scope _ _ ha.2.1
  have hp := Reads.aligned (hg.left_ok h₀) hy (at_site h₀) (hg.live _ hy')
  have he := Reads.proper (hg.reader_ok h₀) hx hy
  have hj : j ≤ U := by unfold U turnH; omega
  rw [reply]
  refine (Yields.cond (w' := Reads.time (normW L)+(1+(72+acceptW m L w+w'))) (h' := U)
    hp ?_ ?_).weaken (by unfold replyW; omega) (by unfold U turnH; omega)
  · intro hal
    refine (Yields.cond (w' := 72+acceptW m L w+w') (h' := U) he ?_ ?_).weaken le_rfl
      (by unfold U turnH; omega)
    · intro hpr
      obtain ⟨e,hc,hg'⟩ := hg.accept_ok hf hi hl ha hal hpr
      exact (Yields.seq hc (hq e hg')).weaken (by omega) (by unfold U turnH; omega)
    · intro hn
      exact (hg.send_ok h₀ (Plan.addr4 hx hy hx hy)
        (broken_pair hm hg.live hx' hy' hn)).weaken (by omega) hj
  · intro hn
    exact (hg.send_ok h₀ (Plan.addr4 hy hy hy hy)
      (broken_site hm hg.live hy' hn)).weaken (by omega) hj

theorem turn_ok (hm : Many K) (hf : Fast.Avoids F w P)
    (hi : free Y (i.val+1)) (hl : n u = l.val)
    (hq : Closes g b h j z k c W T (Function.update n u (l.val+1)) A C i.val q w' H) :
    Yields g (turn F i u l q) (pack z k c T f Y) (Alarm A C c k)
      (turnW m L w+w') (max (turnH m L b j P) H) := by
  have hp := Peek.arg (A := Buffer d m L) g (pack z k c T f Y)
  obtain ⟨⟨v,x,y⟩,hc,ha⟩ := Plan.choose_ok (scheme_ok hp) (hg.reader_ok hp) hg.pace hl
  have hh := hg.reply_ok hm hf hi hl (v := v) (x := x) (y := y) ha hq
  have hl' : Stride.time l.val (normW L) ≤ Stride.time m (normW L) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right l.isLt.le _)) _
  exact (Yields.keep hc hh).weaken (by unfold turnW; omega) (by unfold turnH; omega)

end Good
end Rank2.Internal.Star.Board
