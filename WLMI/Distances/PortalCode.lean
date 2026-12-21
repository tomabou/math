import WLMI.Distances.PortalExit

/-! # Preparing the three-port graph, bit source and price readout -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Three
open Function Near Conga LV
variable {K : Type} [Field K] {n d h k l N b : ℕ} {i j : Fin n} {s t : Key}

structure Gear (n N h k : ℕ) : Prop where
  pos : 0 < n
  cap : 4*n < 2^k
  size : (k+1)*2^k ≤ N
  depth : N ≤ 2^h

theorem gear (hn : 0 < n) :
    Gear n (Rapid.length (n+n)) (Rapid.depth (n+n)) (Rapid.bins (n+n)) :=
  ⟨hn,by have := Rapid.power (n+n); omega,le_rfl,Rapid.length_le _⟩

theorem Gear.space (G : Gear n N h k) : 4*n ≤ N :=
  G.cap.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans G.size)

theorem Gear.height (G : Gear n N h k) : 4*n ≤ 2^h := G.space.trans G.depth

variable [DecidableEq K] (G : Gear n N h k)
include G

def make (K : Type) [Field K] [DecidableEq K] (d l : ℕ) : Kit K n d N h l :=
  device (by have := G.pos; omega) (by have := G.space; omega) (by have := G.height; omega)

def priceTable (K : Type) [Field K] [DecidableEq K] : Book K n h :=
  Buffer.balanced h G.pos (by have := G.height; omega)

def seek (K : Type) [Field K] [DecidableEq K] (d l : ℕ) :
    Jet K (Net K n d) (Option (Result n)) :=
  let J := make G K d l
  ⟨_,bits N l,search J (inserter J k (k+1) (by omega) G.size G.depth) (priceTable G K)⟩

theorem seek_ok {m : Net K n d} {I : Dists n → Prop} {Q : Result n → Prop}
    (R : Laws m I Q) :
    (seek G K d l).Gives l m (risk n N) (bill n d h l k)
      (fun z => ∃ y, z = some y ∧ Q y) :=
  search_ok (make G K d l) (inserter _ k (k+1) (by omega) G.size G.depth)
    (priceTable G K) G.cap R

end WLMI.Three

namespace WLMI.Portal
open Function Near Layer Three LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n d h k l N : ℕ}

abbrev Query (K : Type) (n d : ℕ) := Labels n × Half.Part K n (n+n) d × Wt (n+n) × Prices n
def setupFee (n d : ℕ) := 10000*(n+1)*(d+1)
def boardCode : Build K (fun z : Lab (n+n) n × Query K n d =>
    board z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (setupFee n d) := by
  apply Build.limit
  · unfold board
    apply pair
    · apply Half.combine
      · apply table
        unfold receiver gaps
        apply pair
        · chrom
        · apply Build.cond
          · chrom
          · exact Half.zeros
          · chrom
      · apply table; exact pair key0 Half.zeros
    · apply pair
      · apply table; apply pair
        · chrom
        · apply Build.cond
          · chrom
          · chrom
          · exact Half.zeros
      · apply pair
        · apply table; unfold route; chrom
        · apply table; chrom
  · unfold setupFee; norm_num
    have hu := Nat.mul_le_mul_left n (show max (1+d*5) 15 ≤ 16+d*5 by omega)
    have hv := Nat.mul_le_mul_left n (show max 15 (1+d*5) ≤ 16+d*5 by omega)
    ring_nf at hu hv ⊢; omega

def readout (z : Query K n d × Option (Result n)) : Prices n :=
  reconstruct z.1.1.1 z.1.2.2.2 (z.2.getD (blank n,none))

def exitFee (n : ℕ) := 1000*(n+1)
def readoutCode : Build K (@readout K n d) (exitFee n) := by
  apply Build.limit
  · apply Build.seq (f := fun z : Query K n d × Option (Result n) =>
      (z.1,z.2.getD (blank n,none)))
      (g := fun z => reconstruct z.1.1.1 z.1.2.2.2 z.2)
    · apply pair
      · scalar
      · apply Build.getD
        · scalar
        · apply pair
          · exact table (atom .nil)
          · scalar
    · unfold reconstruct realPrices liftPrices leftPrice
      dsimp only
      apply pair <;> apply table <;> chrom
  · unfold exitFee; norm_num; ring_nf; omega

variable (G : Gear n N h k)
def initialFee (n d h : ℕ) := 10+Scatter.cost n (n+n) h+setupFee n d

def netCode (G : Gear n N h k) : Build K (fun z : Query K n d =>
    net z.1 z.2.1 z.2.2.1 z.2.2.2) (initialFee n d h) := by
  let T := Buffer.balanced (K := K) (X := Option (Fin n)) (m := n+n) h
    (by have := G.pos; omega) (by have := G.height; omega)
  apply Build.limit
  · exact (pair ((atom .fst).proj₁.seq (Scatter.code T)) (atom .copy)).seq boardCode
  · unfold initialFee; omega

def solve (G : Gear n N h k) (d l : ℕ) : Jet K (Query K n d) (Prices n) :=
  ((seek G K d l).input (netCode G)).carry.applyB readoutCode

def solveFee (n d h l k : ℕ) := initialFee n d h+bill n d h l k+3+2+exitFee n

variable {D : Tab K n (n+n)} {S : Pair K n (n+n)}
  {U : Half.Part K n (n+n) d} {w : Wt (n+n)} {p : Prices n}
  {a b : ℕ} (H : Fast.TreeCost K (Fin n) n a b)
open WLMI.Flag (partition)

theorem solve_ok (hv : Valid D (partition K n) S) (g : Fits S U)
    (hs : NonnegSlack S (gaps w) p)
    {R : Finset (Fin (n+n))} (hc : Common D (partition K n) R)
    (hr : R.card = n) (hf : 0 < defect S) :
    (solve G d l).Gives l (labels S,U,w,p) (risk n N) (solveFee n d h l k)
      (fun y => y = adjust H S w p.1 p.2) := by
  have ha := seek_ok (l := l) G (laws H hv g hs hc hr hf)
  have hb := Jet.Gives.input (x := (labels S,U,w,p)) (netCode G) ha
  apply Jet.Gives.applyB _ hb.carry
  rintro ⟨x,y⟩ ⟨rfl,z,rfl,hz⟩
  exact hz

theorem solve_bound : solveFee n d h l k ≤ 5100000*(n+1)*(d+1)*Half.logs h l k := by
  have ha := Three.charge (n := n) (d := d) (h := h) (l := l) (k := k)
  unfold solveFee initialFee Scatter.cost setupFee exitFee
  unfold Half.logs at ha ⊢
  ring_nf at ha ⊢; omega

end WLMI.Portal
