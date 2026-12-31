import Rank2.Internal.SackRoot

/-! Raw normalized inputs with a once-constructed bordered matrix.
The reader supports bounded tests as well as compression to variable
size, and does not require that the shifted data already pass the
local tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag Surface

abbrev Docket (d m : ℕ) := Both (DenseRaw d m) (Both (Face m) (Layout m))

namespace Docket
variable {K : Type} [Field K] [DecidableEq K] {m n d h w H : ℕ} {A : Wire}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {p : Code A (Docket d m)} {x : A K}
    {σ : Fin n → SiteAddr A m} {τ : Fin n → Fin m} {s : Support m}
    {need : Bool}

def data (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K) : Docket d m K :=
  (normalized z a C b,initial a C b,vector)

def openF (d m : ℕ) : Code (DenseRaw d m) (Docket d m) :=
  .pair .arg (.pair (.seq (.seq .fst .snd) (Dense.load m)) (Read.layout m))

theorem open_ok (hl : Low g h (DenseRaw d m) (normalized z a C b)) (h₂ : 2 ≤ h) :
    Cost g (openF d m) (normalized z a C b) (data z a C b) (Prepared.prepW m) h := by
  have hq := (Peek.fst (A := Raw d m) (B := Star.TableW m)
    g (z,a,C,b) (Rect.normal a C b)).right.cost (h := h) hl.1.2
  have hm := Dense.load_ok hl.1.2.1 hl.1.2.2.1 hl.1.2.2.2 h₂
  have hh := (Cost.arg hl).pair ((hq.seq hm).pair
    (Read.layout_cost (A := DenseRaw d m) g (normalized z a C b) m))
  rw [max_self,Nat.max_zero,max_self,zero_add,zero_add] at hh
  exact hh

def graph (d m : ℕ) : Code (DenseRaw d m) (Edges m) :=
  .tab fun i => .tab fun j => opposite (.isZero (.get (.atIdx (.atIdx .snd i) j) 1 0))

def graphW (m : ℕ) := m*(m*13+2)

theorem graph_ok (hl : Low g h (DenseRaw d m) (normalized z a C b)) :
    Cost g (graph d m) (normalized z a C b)
      (Bag.matrix (Prime.Edge (Rect.normal a C b))) (graphW m) h := by
  have hq := (Peek.snd (A := Raw d m) (B := Star.TableW m)
    g (z,a,C,b) (Rect.normal a C b)).cost (h := h) hl.2
  have he (i j : Fin m) :
      Tests g (opposite (.isZero (.get (.atIdx (.atIdx .snd i) j) 1 0)))
        (A := DenseRaw d m) (normalized z a C b) (Prime.Edge (Rect.normal a C b) i j)
        11 h :=
    (Tests.make ((((hq.get i).get j).cell 1 0).test) decide_eq_true_iff).opposite
  have hc := Cost.table (I := Fin m) (B := Mask m)
    (v := Bag.matrix (Prime.Edge (Rect.normal a C b)))
    (fun i => tab_mask (S := {j | Prime.Edge (Rect.normal a C b) i j}) (he i))
  rw [Fintype.card_fin] at hc
  exact hc

structure Valid (g : Gauge K) (h : ℕ) (p : Code A (Docket d m)) (x : A K)
    (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  read : Peek g p x (data z a C b)
  low : Low g h (Docket d m) (data z a C b)
  inj : Function.Injective z

theorem valid (hl : Low g h (DenseRaw d m) (normalized z a C b))
    (h₂ : 2 ≤ h) (hz : Function.Injective z) :
    Valid g h .arg (data z a C b) z a C b :=
  ⟨Peek.arg ..,(open_ok hl h₂).low,hz⟩

def table (p : Code A (Docket d m)) : Fetch A m := Read.dense ((p.seq .snd).seq .fst)
def rows (p : Code A (Docket d m)) := (p.seq .snd).seq .snd
def letters (p : Code A (Docket d m)) := ((p.seq .fst).seq .fst).seq .fst

def detect (p : Code A (Docket d m)) (σ : Fin n → SiteAddr A m) (hd : 6 ≤ d) :=
  Read.detect (table p) (rows p) σ (letters p) hd

def give (p : Code A (Docket d m)) (σ : Fin n → SiteAddr A m) (hd : 6 ≤ d) :=
  Read.produce (table p) (rows p) σ (letters p) hd

namespace Valid
variable (hp : Valid g h p x z a C b)
include hp

theorem reads : ReadsAt g (table p) x (initial a C b) 42 h :=
  Read.dense_ok (hp.read.right.left.cost hp.low.2.1)

theorem layout : Cost g (rows p) x vector 0 0 :=
  hp.read.right.right.cost (h := 0) (fun _ _ => trivial)

theorem alphabet : Cost g (letters p) x z 0 h :=
  hp.read.left.left.left.cost hp.low.1.1.1

theorem detect_ok [Nonempty (Fin n)] (hd : 6 ≤ d) (hs : Addresses g σ x τ)
    (hc : Bundle.Covers τ s) :
    Tests g (detect p σ hd) x (¬Vanishes a C b s 0) (Read.detectW n 42) (Read.detectH n h) :=
  Read.detect_ok hp.reads hp.layout hs hp.alphabet hd hp.inj hc 0

theorem give_ok [Nonempty (Fin n)] (hd : 6 ≤ d) (hs : Addresses g σ x τ)
    (hc : Bundle.Covers τ s) (hn : ¬Vanishes a C b s 0) :
    Yields g (give p σ hd) x (RightAnswer need a C b)
      (Read.produceW m n 42) (Read.produceH n h) :=
  (Read.produce_ok hp.reads hp.layout hs hp.alphabet hd hp.inj hc hn).imp
    (fun _ he => of_witness he need)

theorem data_ok (hs : Addresses g σ x τ) :
    Cost g (Read.data (table p) (rows p) σ) x
      (Bundle.subL τ a,Bundle.subB τ C,Bundle.subR τ b) (Read.dataW n 42) h :=
  Read.data_ok hp.reads hp.layout hs

end Valid

theorem zero_ok (g : Gauge K) (x : A K) (hv : Vanishes a C b (Support.all m) 0) :
    Yields g (noWitness m) x (RightAnswer need a C b) (1+m*3) 2 :=
  (noWitness_ok g x hv).imp (fun _ he => of_witness he need)

def yes (m : ℕ) : Code A (Prediction m) := .pair (.flag true) (Bridge.Scene.zero m)

theorem yes_ok (g : Gauge K) (x : A K) (hv : ¬Vanishes a C b (Support.all m) 0) :
    Yields g (yes m) x (RightAnswer false a C b) (1+m*3) 2 := by
  have h₀ := Cost.table (p := fun _ : Fin m => (Code.lit false : Code A _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g x false)
  rw [Fintype.card_fin] at h₀
  exact ⟨_,(Cost.flag g x true).pair h₀,Or.inr ⟨rfl,hv,by simp⟩⟩

end Docket
end Rank2.Internal.Cut
