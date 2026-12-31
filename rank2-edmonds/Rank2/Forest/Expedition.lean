import Rank2.Forest.RootAddress
import Rank2.Forest.Book

/-! One complete simultaneous movement from a nonempty pass.
The price includes the realized final retry scale. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Visit
open Internal Circuit Micro Code Run Polynomial Retry Job
open scoped Classical

variable {m p k d w c h t n U H : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {Y : Memory m p} {o : Visit Y} {single : Bool}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {g : Gauge K} {a : A K} {x : Fin m → K} {cost bill : ℕ → ℕ}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)} {z : Fin d → K}
    {hd : 15 ≤ d} {s : Pointers Y.forest.active p}
    {D ε : ℝ} {P : ℕ[X]} {r : Inner.Catalogue d m}
    {E : Engine d m (Channel p)} {l : List (Test (Key m (Channel p) Unit))}

abbrev Ticket (o : Visit Y) := o.Book × Receipt m Y.nodes

def travel (o : Visit Y) (s : Pointers Y.forest.active p)
    (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Inner.Catalogue d m) (E : Engine d m (Channel p)) (n U : ℕ)
    (l : List (Test (Key m (Channel p) Unit))) :
    Flow A (fun _ : o.Ticket => Point m) :=
  (o.issue s hd Z q r).bind fun j =>
    (batch hd E Y.forest Board.live o.scale n U (.seq .fst Z)
      (q.pull .fst) l (j.jobs s hd Z q.center)).bind fun p =>
        .send (j,p) .arg

def Outcome (o : Visit Y) (s : Pointers Y.forest.active p)
    (g : Gauge K) (t : ℕ) (hd : 15 ≤ d) (z : Fin d → K) (C : Mid m K)
    (R : EntryTable m p K) (v u : Probe p K) (x : Fin m → K)
    (l : List (Test (Key m (Channel p) Unit))) (Z : Code A (Point d))
    (q : Depot A m (Channel p) Unit) (ticket : o.Ticket) (y : Fin m → K) :=
  o.first.ready hd z (Board.place C R v u) ticket.1.short ∧
    Batch Y.forest Board.live g t z (Board.place C R v u) x l
      (ticket.1.jobs s hd Z q.center) o.scale ticket.2 y

def Trip (E : Engine d m (Channel p)) (g : Gauge K) (t n U H : ℕ)
    (cost bill : ℕ → ℕ) (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) (x : Fin m → K) (l : List (Test (Key m (Channel p) Unit)))
    (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (a : A K) (z : Fin d → K) :=
  ∀ (B : Wire) (y : B K) (s : List (Test (Key m (Channel p) Unit))), weight s ≤ 72708*m →
    Setup E g t n U H cost bill Y.forest Board.live (Board.place C R v u) x
      (l ++ s) (.seq .fst Z) (q.pull .fst) (a,y) z

def fare (o : Visit Y) (D ε : ℝ) (w n : ℕ) (bill : ℕ → ℕ) (s : ℕ) :=
  Ballot.respondW m w + (∑ i ∈ o.reply.chosen, Inner.invoices Y.forest D ε w i) +
    batchW n (bill s)

theorem traveled (ho : o.Valid single k C R v u) (hp : Y.Prepared C R v)
    (hs : s.Valid R) (hr : Inner.Uniform r D ε P)
    (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hd : 15 ≤ d) (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hc : c ≤ h) (hh : 2 ≤ h) (hw : 2 ≤ w)
    (hu : 72708*m ≤ U) (hn : 2*m ≤ 2^n)
    (hX : Cost g q.center a x 0 t) (hl : Clear (Board.place C R v u).read l)
    (ht : Trip E g (t+(4*c+20)+3) n U H cost bill Y C R v u x l Z q a z)
    (hdm : 0 < o.demand) :
    Flows g (o.travel s hd Z q r E n U l) a
      (fun ticket y w' => o.Outcome s g (t+(4*c+20)+3) hd z C R v u x l Z q ticket y ∧
        w' ≤ o.fare D ε w n bill ticket.2.last)
      (max (max (Ballot.respondH h) (P.eval (c+h+d+m))) H) := by
  have hi := issued ho hp hs hr hq hd hz hg hc hh hw
  refine Flows.bind hi ?_
  rintro j ⟨a',y⟩ w' ⟨hj,hw'⟩
  have ha : a' = a := hj.2.1
  subst a'
  have hZ : Cost g Z a z 0 c := ⟨hz.weaken le_rfl (Nat.zero_le _),hg.2⟩
  have ho' := Book.opening ho hj hZ hX hu hn le_rfl hl
  have hh' := (Job.volume_bound (j.jobs s hd Z q.center)).trans ho'.scale
  have hw₀ : weight (tests (j.jobs s hd Z q.center)) ≤ 72708*m :=
    (Nat.le_add_left ..).trans (hh'.trans o.scale_le)
  have ht' := ht j.long.wire y _ hw₀
  have hf := batch_ok hd ht' ho' (by unfold scale; omega)
  refine hf.bind_same ?_
  rintro p b i ⟨hv,hi'⟩
  refine Flows.send (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ ⟨⟨hj.1,hv⟩,?_⟩
  exact Nat.add_le_add hw' (by simpa using hi')

end Rank2.Forest.Visit
