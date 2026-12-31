import NR53.PackKey
import NR53.PackPlan

/-! Convert the given singleton addresses into the exact inverse permutation used by this ordinary call. Empty sets and noncontiguous original names are covered. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset

section
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Rack Recovery.Extract
variable {g : Grid F}
variable {r : ℕ} {I : Selection r} {u : ↥I → Fin x.n} {f : Mem ℕ}

structure Assignment (x : Board) (u : ↥I → Fin x.n) (f : Mem ℕ) : Prop where
  inj : Function.Injective u
  covers : ∀ i, x.unitTest i.val = true ↔ ∃ j, u j = i
  stored : ∀ i, f i.val.val = (u i).val

def relabel (x : Board) (k r : ℕ) (f : Mem ℕ) :=
  tab 0 r fun i => 2*k + back x.units (f i)

namespace Ready
variable (h : Ready x R S)
include h
theorem covers (i : Fin x.n) : x.unitTest i.val = true ↔
    ∃ j : (x.loom g).Leftovers, h.solo j = i := by
  constructor
  · intro s
    obtain ⟨j,e⟩ := x.listed_units.onto i s
    obtain ⟨l,y⟩ := (x.loom g).position_bij.2 j
    exact ⟨l,(congrArg x.listed_units.atId y).trans e⟩
  · rintro ⟨j,rfl⟩; exact x.listed_units.hit ((x.loom g).position j)

theorem assignment (j : Assignment x u f) (g : Grid F) :
    ∃ e : ↥I ≃ (x.loom g).Leftovers,
      (∀ i, h.solo (e i) = u i) ∧
      (∀ i, relabel x (x.loom g).k r f i.val.val = (e i).val.val) := by
  have v (i : ↥I) := (h.covers (g:=g) (u i)).mp ((j.covers _).mpr ⟨i,rfl⟩)
  choose b w using v
  have t : Function.Bijective b := by
    refine ⟨fun i l s => j.inj ((w i).symm.trans ((congrArg h.solo s).trans (w l))),?_⟩
    intro i
    obtain ⟨a,e⟩ := (j.covers _).mp ((h.covers (g:=g) _).mpr ⟨i,rfl⟩)
    exact ⟨a,h.solo_inj g ((w a).trans e)⟩
  refine ⟨Equiv.ofBijective b t,w,fun i => ?_⟩
  rw [relabel,tab_in _ _ i.val.isLt,j.stored,← w,solo,
    x.listed_units.location ((x.loom g).position (b i))]
  exact Nat.add_sub_of_le (Rack.single.mp (b i).property)

end Ready

end

/-! A terminal call needs the current masks and singleton tip array. The compact Loom and its inverse addressing are internal. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
open Rack Recovery Recovery.Book
open NR53.Interval Front Ordinary

abbrev Command (F : Type) := Data F × Register F × (ℕ × Answer × Mem ℕ) × ℕ × ℕ × Bool

def dispatch (x : Command F) : Request F := (compact x.1,x.2.2.2)

def makeJob (x : Command F) : Extract.Job F :=
  ( ((x.2.2.1.1,x.2.1.1.2),x.2.2.1.2.1,
      relabel (base x.1) (compact x.1).k x.2.2.1.1 x.2.2.1.2.2),
    (base x.1).packet x.1.2.2.1 x.2.1, dispatch x)

def startTime (x : Command F) : ℝ := (x.1.1.1:ℝ) + x.2.2.1.1 + 1

theorem pay_relabel (x : I → Board) (k r : I → ℕ) (f : I → Mem ℕ)
    (b : Budget T) (m : ∀ i, ((x i).n:ℝ) ≤ T i) (l : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => (x i,k i,r i,f i)) (fun i => relabel (x i) (k i) (r i) (f i)) T := by
  have a := Paid.input (F:=F) (a:=fun i => (x i,k i,r i,f i)) (T:=T)
  have u := pay_back (pay_units (F:=F) x b m) b (fun i =>
    (Nat.cast_le.mpr (x i).listed_units.le).trans (m i))
  let Y := Mem ℕ × ℕ × ℕ × Mem ℕ
  have z := Fixed.var (F:=F) (X:=Y)
  have y := Fixed.var (F:=F) (X:=Y × ℕ)
  have v := y.fst.fst.get (y.fst.snd.snd.snd.get y.snd)
  exact ((a.fst.seq u).pair a.snd).seq
    (z.snd.snd.fst.payTab (.num 0) (((Fixed.num 2).times y.fst.snd.fst).inc v) _ b l)

/-! Time for a complete root assembly from the terminal display and lower register. The page handle is passed unchanged except for its root slot. -/
theorem pay_job : Paid F (id : Command F → Command F) makeJob startTime := by
  have b : Budget (startTime (F:=F)) := fun i => by unfold startTime; simp; positivity
  have m : ∀ i : Command F, (i.1.1.1:ℝ) ≤ startTime i := fun i => by
    unfold startTime; linarith [Nat.cast_nonneg (α:=ℝ) i.2.2.1.1]
  have e : ∀ i : Command F, (i.2.2.1.1:ℝ) ≤ startTime i := fun i => by
    unfold startTime; linarith [Nat.cast_nonneg (α:=ℝ) i.1.1.1]
  have a := Paid.input (F:=F) (a:=(id : Command F → Command F)) (T:=startTime)
  have u := a.fst.seq (pay_base _ b m)
  have q := a.fst.snd.snd.fst.pair u
  have k := q.seq (pay_offset _ _ b m)
  have d := a.snd.snd.fst
  have t := (u.pair (k.pair (d.fst.pair d.snd.snd))).seq (pay_relabel _ _ _ _ b m e)
  have z := (a.fst.snd.snd.fst.pair (u.pair a.snd.fst)).seq (pay_packet _ _ _ b m)
  have s := a.fst.seq (pay_compact _ b m)
  exact ((d.fst.pair a.snd.fst.fst.snd).pair (d.snd.fst.pair t)).pair
    (z.pair (s.pair a.snd.snd.snd))

end

/-! Mathematical premises and conclusion of a call in terms of the uncompressed terminal system and the original weighted masks. -/
section
variable {F : Type} [Field F] [DecidableEq F]
open Rack Recovery Recovery.Book
open NR53.Interval Front Ordinary
open Skew Skew.Hubs Wedge Wedge.Recover
open Recovery.Extract Substitute.Pool
universe u
variable {δ : ℝ} {k : ℕ}

def Sound (a : Command F) (z : Region) {h : ℕ}
    (E : Mat F a.2.2.1.1 a.2.1.1.2) (w : Fin a.2.1.1.2 → ℤ) (P : NR53.Prices a.2.2.1.1 h) : Prop :=
  let x := a.1
  let r := a.2.1
  let s := a.2.2.1.2.1
  let J := chosen r.1.2 s.1
  let I := chosen a.2.2.1.1 s.2
  ∃ (U H : Type) (_ : Fintype U) (D : Skew.Family F (Fin x.1.1) U) (R : Hubs D H)
    (S : Set H) (j : Ready (base x) R S) (b : ↥I → Fin x.1.1)
    (π σ : Fin x.1.1 → ℤ) (A : Form F (Fin x.1.1 → F))
    (Q : H → Tagged F (Fin x.1.1) (Fin r.1.2)) (cost : Fin r.1.2 → ℤ)
    (L : H → Set (Fin r.1.2)),
    j.Shown x.2.2.1 ∧ (∀ i, r.2.1 i.val = π i) ∧
      (∀ i, σ i = sign ((base x).row i.val)) ∧
      Groups.Prices R S π σ A Q cost L ∧
      Assignment (base x) b a.2.2.1.2.2 ∧
      Faithful E w P J I R S b π σ A Q cost ∧ Branches.{u} (base x) x.2.2.1 r z R S π σ Q

def Report (k : ℕ) (a : Command F) {h : ℕ}
    (E : Mat F a.2.2.1.1 a.2.1.1.2) (w : Fin a.2.1.1.2 → ℤ) (P : NR53.Prices a.2.2.1.1 h)
    (t : Extract.Readout F) : Prop :=
  let r := dispatch a
  let y := t.1.1
  let K₀ := chosen a.2.1.1.2 t.2.1
  let T := chosen a.2.2.1.1 t.2.2
  let J := chosen a.2.1.1.2 a.2.2.1.2.1.1
  let I := chosen a.2.2.1.1 a.2.2.1.2.1.2
  y = resolve k r ∧ r.1.From (stopAt k r) y ∧
    Tight E w P J I K₀ T ∧ T.card + 2 * r.1.profit y = I.card ∧
    (MaxTie E w P J I K₀ T ∨ stopAt k r ≠ r.1.r ∧
      stopAt k r ≤ r.1.length y ∧ 0 < r.1.profit y)

/-! Single-program guarantee including the construction of the compact instance, all inverse tables and the root extraction records. -/
set_option maxHeartbeats 270000 in
theorem weighted (F : Type) [Field F] [DecidableEq F] (v : 0 < k) (e : 0 < δ) :
    ∃ (p : Code F (Command F) (Extract.Readout F)) (J K L M : ℕ),
      ∀ (a : Command F) (n : ℕ) (z : Region) {h : ℕ}
        {E : Mat F a.2.2.1.1 a.2.1.1.2} {w : Fin a.2.1.1.2 → ℤ} {P : NR53.Prices a.2.2.1.1 h},
      Extract.Allowed (dispatch a) n → Sound.{u} a z E w P →
      ∃! t : Extract.Readout F × ℕ, Returns p a t.1 t.2 ∧ Report k a E w P t.1 ∧
        (t.2:ℝ) ≤ J * startTime a + (K * charge k δ (dispatch a) n + L * target δ z.m z.N +
          M * ((a.2.2.1.1:ℝ) + a.2.1.1.2 + 1)) := by
  obtain ⟨d,J,hd⟩ := pay_job (F:=F)
  obtain ⟨p,K,L,M,hp⟩ := Extract.weighted.{u} F v e
  refine ⟨.seq d p,J,K,L,M,?_⟩
  intro a n z h E w P hy hg
  obtain ⟨U,H,_,D,R,S,j,b,π,σ,A,Q,c,B,show₀,price,row,pr,asgn,hf,hb⟩ := hg
  obtain ⟨o⟩ := j.numbered a.1.2.2.1
  obtain ⟨q,hq,hz⟩ := j.assignment asgn a.1.2.2.1
  have hw := Ready.plan show₀ o price row pr hb
  obtain ⟨t,⟨hr,h₁,h₂,h₃,h₄,h₅,ht⟩,_⟩ :=
    hp ((base a.1).packet a.1.2.2.1 a.2.1) (dispatch a) n z
      (U:=U) (H:=H) (N:=a.1.1.1) (D:=D) (R:=R) (S:=S) (d:=j.fan) (a:=j.rack o)
      (π:=π) (σ:=σ) (A:=A) (Q:=Q) (cost:=c) (m:=a.2.2.1.1) (h:=h)
      (P:=P) (E:=E) (w:=w) (s:=a.2.2.1.2.1) (u₁:=b)
      (f:=relabel (base a.1) (compact a.1).k a.2.2.1.1 a.2.2.1.2.2) (q:=q) hy hw hf hq hz
  have hv : p.run (makeJob a) = t := hr
  refine ⟨(Code.seq d p).run a,⟨rfl,?_⟩,fun _ y => y.1.symm⟩
  have eq : (d.run a).1 = makeJob a := (hd a).1
  rw [Code.run,eq,hv]
  simp only [Nat.cast_add]
  exact ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,add_le_add (hd a).2 ht⟩

end

end NR53.Packing
