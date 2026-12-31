import Rank2.Device.Indices.Kernels
import Rank2.Device.Indices.Input
import Rank2.OnlineMatrix.Product
import Rank2.OnlineMatrix.Gauss
import Rank2.Online.Tab
import Rank2.Online.Branch

/-! A compositional check on the keys in a physical wire. For each
wire, the check includes the actual keys of every indexed subtable.
It does not impose an integer bound on arbitrary fixed-type values.
-/
set_option autoImplicit false
namespace Rank2.Device.Indices
open Online Online.Address

variable {k l n a b c d : ℕ} {I J K T : Type} {U V W : Wire}

def Keyed (k : ℕ) : (W : Wire) → Storage W K → Prop
  | .fixed _,_ | .field,_ => True
  | .prod U V, x => Keyed k U x.1 ∧ Keyed k V x.2
  | .table _ V, x => Fits x k ∧ ∀ i, Keyed k V (x.read i).val

variable {x : Storage W K} {t : Store I (Storage W K)}

theorem Keyed.mono (h : Keyed k W x) (hl : k ≤ l) : Keyed l W x := by
  induction W with
  | field | fixed => trivial
  | prod _ _ u v => exact ⟨u h.1,v h.2⟩
  | table _ _ u => exact ⟨h.1.mono hl,fun i => u (h.2 i)⟩

theorem Keyed.put (h : Keyed k (Table I W) t) (i : I) (hv : Keyed k W x) :
    Keyed k (Table I W) (t.put i x).val := by
  classical
  refine ⟨h.1.write ..,fun j => ?_⟩
  rw [Store.read_put]
  split
  · exact hv
  exact h.2 j

theorem Keyed.collect [Address I] [Listing I] (hk : (span I).size ≤ k)
    {f : I → Run (Storage W K)} (h : ∀ i, Keyed k W (f i).val) :
    Keyed k (Table I W) (Listing.collect f).val := by
  refine ⟨(Standard.collect f).bits.mono hk,fun i => ?_⟩
  rw [Listing.read]
  exact h i

theorem Keyed.matrix {z : Storage (Mat I J) K} (hz : MatrixFits z k k) :
    Keyed k (Mat I J) z :=
  ⟨hz.1,fun i => ⟨hz.2 i,fun _ => trivial⟩⟩

theorem Keyed.input {d m : ℕ} {z : Storage (Rank2.Extension.Request d m) K}
    (h : InputFits z k k) : Keyed k (Rank2.Extension.Request d m) z :=
  ⟨⟨h.1,fun _ => trivial⟩,.matrix h.2.1,.matrix h.2.2.1,.matrix h.2.2.2⟩

/-- A local input/output condition for actual EC objects. -/
def Keeps (k : ℕ) {p : Code U V} (e : EC p c b) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (f : K → ℕ) {u : Storage U K},
    Keyed k U u → Keyed k V (e.run f u).val

namespace Keeps

theorem arg : Keeps k (EC.arg (A:=U) (c:=c)) := fun _ _ x => x
theorem left : Keeps k (EC.fst (A:=U) (B:=V) (c:=c)) := fun _ _ x => x.1
theorem right : Keeps k (EC.snd (A:=U) (B:=V) (c:=c)) := fun _ _ x => x.2

theorem mono {p : Code U V} {e : EC p c a} (s : Keeps k e)
    (h : c ≤ d) (g : a ≤ b) : Keeps k (e.mono h g) := s

theorem seq {p : Code U W} {q : Code W V} {e : EC p c a} {f : EC q c b}
    (s : Keeps k e) (t : Keeps k f) : Keeps k (e.seq f) :=
  fun g _ hu => t g (s g hu)

theorem keep {p : Code U W} {q : Code (Both U W) V} {e : EC p c a} {f : EC q c b}
    (s : Keeps k e) (t : Keeps k f) : Keeps k (e.keep f) :=
  fun g _ hu => t g ⟨hu,s g hu⟩

theorem pair {p : Code U W} {q : Code U V} {e : EC p c a} {f : EC q c b}
    (s : Keeps k e) (t : Keeps k f) : Keeps k (e.pair f) :=
  fun g _ hu => ⟨s g hu,t g hu⟩

theorem read {p : Code U (Table I V)} {q : Code U (Addr I)}
    {e : EC p c a} {f : EC q c b} (s : Keeps k e) (hc : a+b+1 ≤ c) :
    Keeps k (e.read f hc) :=
  fun h x hu => (s h hu).2 (f.run h x).val

theorem write [DecidableEq I] {p : Code U (Table I V)} {q : Code U (Addr I)}
    {r : Code U V} {e : EC p c a} {f : EC q c b} {g : EC r c d}
    (s : Keeps k e) (t : Keeps k g) (hc : a+b+d+1 ≤ c) :
    Keeps k (e.write f g hc) :=
  fun h x hu => (s h hu).put (f.run h x).val (t h hu)

theorem tab [Address I] [Listing I] [Fintype I]
    {p : I → Code U V} {e : ∀ i, EC (p i) c a} (s : ∀ i, Keeps k (e i))
    (hi : (span I).size ≤ k) (hc : a+Listing.fee I+1 ≤ c) :
    Keeps k (EC.tab e hc) :=
  fun h x hu => Keyed.collect (f:=fun i => (e i).run h x) hi (fun i => s i h hu)

theorem cond {t : Code U Flag} {p q : Code U V}
    {e : EC t c a} {f : Unit → EC p c b} {g : Unit → EC q c d}
    (s : Keeps k (f ())) (u : Keeps k (g ())) (hc : a+max b d+1 ≤ c) :
    Keeps k (e.cond f g hc) := by
  intro K _ _ h x hx
  simp only [EC.cond,branch,chain]
  split
  · exact s h hx
  exact u h hx

section
variable [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
    [Fintype I] [Fintype J] [Fintype T]

theorem mul (C : UniformMM.Config) (n : ℕ)
    (h : 8+Listing.fee I+Listing.fee J+Listing.fee T ≤ c)
    (hi : (span I).size ≤ k) (hj : (span J).size ≤ k) :
    Keeps k (Ordinal.mul C n h) :=
  fun g x _ => Keyed.matrix ((Indices.mul C n g x).1.mono hi hj)

theorem gauss (C : UniformMM.Config) (n : ℕ)
    (h : 8+Listing.fee I+Listing.fee J ≤ c)
    (hi : (span I).size ≤ k) (hj : (span J).size ≤ k) :
    Keeps k (Ordinal.gauss C n h) :=
  fun g x _ => ⟨trivial, Keyed.matrix ((Indices.gauss C n g x).1.mono hj hi)⟩

end
end Keeps
end Rank2.Device.Indices
