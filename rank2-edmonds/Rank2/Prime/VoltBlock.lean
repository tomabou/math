import Rank2.Prime.VoltTriangle

/-! From a first conflicting extension to a local witness, or a global contradiction in decision mode. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}
variable {S : Set (Fin m)}
open scoped Classical


omit [DecidableEq K] in
theorem impossible (ht : (2:K) = 0) (ho : Order W o σ τ μ) (hg : Naji.Prime (Edge W))
    (hw : Standard W) (hf : Full W) (hp : Anchors W p q)
    (hm : Magnitude W (radii W p) c) (hs : Straight W)
    (ha : Agrees W p τ o μ m f) (hv : stable W p σ f i.val)
    (h : ∃ j, clash W p σ f i j) :
    ¬ Mute W (Support.all m) := by
  intro hx
  have hh := hx.silent hw
  have he : WedgesOn W (fun a => a = σ i ∨ before μ i a) :=
    fun _ _ _ _ _ _ hn _ _ => hh.first_zero rfl rfl rfl (hf.lock hw hn)
  obtain ⟨a,b,e,f,g,h'⟩ := obstructed ht ho hg hm hw hs ha hv h he
  exact h' (of_pulse ht hm hw f g e (hp.off b) (Prime.identity hh hf hg (hp.off b) f g e))

def affected (E : Supply d m) (i : Fin m) : Test d m :=
  address (.atIdx (ord d m) i)
    (fun u => .seq .fst (.seq .fst (chain (around E.o u) (respond E u)))) E.o

def block (E : Supply d m) (i : Fin m) : Test d m :=
  chain (check E i.val) (affected E i)

theorem affected_ok (ha : Available E T true) (hr : Ready g h z W)
    (ht : (2:K) = 0) (ho : Order W o σ τ μ) (hw : Rich W) (hp : Anchors W p q)
    (hm : Magnitude W (radii W p) c) (hs : Spread W)
    (hd : Agrees W p τ o μ m f) (hv : stable W p σ f i.val)
    (h' : ∃ j, clash W p σ f i j) (he : WedgesOn W (past μ i.val)) :
    Executes T g h 44 (affected E i) ((((z,W),p,q),σ,τ),f) (Check W 5 U) := by
  apply dispatched (n := 43) (e := .atIdx (ord d m) i) (low hr ht f p q σ τ) (i := σ i)
    rfl (by simp only [ord,Code.atIdx,cap];decide)
  apply Executes.via (Cost.fst (low_tree hr p q σ τ) _)
  apply Executes.via (Cost.fst (refs_low hr p q) _)
  apply then_check (L := 34) (around_ok hr hw.standard hw.full he E.o (σ i))
  intro hx
  exact respond_ok ha hr ht hw hp hm hs
    (obstructed ht ho hw.prime hm hw.standard hw.straight hd hv h' hx)

theorem block_ok (ha : Available E T true) (hr : Ready g h z W)
    (ht : (2:K) = 0) (ho : Order W o σ τ μ) (hw : Rich W) (hp : Anchors W p q)
    (hm : Magnitude W (radii W p) c) (hs : Spread W)
    (hd : Agrees W p τ o μ m f) (hv : stable W p σ f i.val)
    (h' : ∃ j, clash W p σ f i j) :
    Executes T g h 53 (block E i) ((((z,W),p,q),σ,τ),f) (Check W 5 U) := by
  apply then_check (L := 44) (check_ok ha hr ht ho hw.standard hw.full hm hw.straight
    (n := i.val) (local_exact ht ho hw.prime hv))
  exact affected_ok ha hr ht ho hw hp hm hs hd hv h'

end Voltage

end Scan

end Rank2.Prime
