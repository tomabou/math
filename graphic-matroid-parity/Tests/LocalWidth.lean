import GMP.Audit.Arithmetic
import GMP.Tiered.Setup

/-!
# Width of every installed short-list table

For the actual branch the three tables have at most 2^(w/2)
entries each. Here w = ⌈log₂(2n)⌉ and the exponent is rounded
down. The conclusion includes partial words and place values.
The separate time bound includes the work of generating each entry.
-/

namespace GMP.LocalWidth

open GMP.Near

private theorem constant_le (f : Bool) :
    Scale.constant (Partition.smallFactor f 4) 96 ≤ 2^226 := by
  have steps : Partition.smallFactor f 4+96+2 ≤ 2^32 := by cases f <;> decide
  rw [Scale.constant,show (226:ℕ) = 32*6+34 by decide,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left steps _)

set_option exponentiation.threshold 470 in
private theorem half {p w : ℕ} (big : 2^470 ≤ w) (hp : p^6 ≤ 2^226*w) :
    24*p^4 ≤ w/2 := by
  have enough : 48^3 * (2^226)^2 ≤ w := by
    calc
      _ ≤ (2^6)^3 * (2^226)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) 3)
      _ = 2^470 := by rw [← pow_mul,← pow_mul,← pow_add]
      _ ≤ w := big
  have test : (48*p^4)^3 ≤ w^3 := by
    calc
      _ = 48^3 * (p^6)^2 := by rw [mul_pow,← pow_mul,← pow_mul]
      _ ≤ 48^3 * (2^226*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
      _ = (48^3 * (2^226)^2)*w^2 := by rw [mul_pow,Nat.mul_assoc]
      _ ≤ w*w^2 := Nat.mul_le_mul_right _ enough
      _ = w^3 := (pow_succ' w 2).symm
  have le : 48*p^4 ≤ w := le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) test
  omega

private theorem guide (d : Tiny.Shape) :
    Micro.Guide.capacity (Micro.Guide.header d.1) ≤ 2^(24*Tiny.radix d^4) := by
  have le : d.1+1 ≤ Tiny.radix d := by unfold Tiny.radix; omega
  have h := (Nat.pow_le_pow_left le 2).trans
    (Nat.pow_le_pow_right (Tiny.pos d) (show 2 ≤ 4 by decide))
  have l := le.trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)
  rw [Scale.guide]
  refine (Nat.mul_le_mul_right _ (show d.1+1 ≤ 2^(d.1+1) from Nat.lt_two_pow_self.le)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- This certificate concerns one orientation and one numerical header. -/
structure Bound (w s : ℕ) (d : Tiny.Shape) : Prop where
  bits : 24*Tiny.radix d^4 ≤ w/2
  transition : (Tiny.generate d).1.2.size ≤ 2^(w/2)
  chips : (Short.tables (s,d.1)).1.1.2.size ≤ 2^(w/2)
  predecessor : (Short.tables (s,d.1)).1.2.2.size ≤ 2^(w/2)
  words : GMP.Audit.Arithmetic.Ranges (2^(w/2)) s d
  decode : Near.Audit.Complete (2^(w/2)) d
  fields : ∀ i, i < (Tiny.generate d).1.2.size →
    Near.Audit.Within (2^(w/2)) ((Tiny.generate d).1.2[i]?.getD Tiny.blank)

private theorem ranges {N s : ℕ} {d : Tiny.Shape}
    (cap : Tiny.capacity (Tiny.header d) ≤ N)
    (ch : 2^(s+s) ≤ N) (key : 2^((d.1+1)^2) ≤ N) :
    GMP.Audit.Arithmetic.Ranges N s d := by
  rw [Tiny.capacity_eq] at cap
  have rows : Tiny.radix d^(d.1*5+d.2*4+33) ≤ N :=
    (Nat.le_mul_of_pos_right _ (Micro.two_pos _)).trans cap
  have masks : 2^(Tiny.cells d*2) ≤ N :=
    (Nat.le_mul_of_pos_left _ (pow_pos (Tiny.pos d) _)).trans cap
  have cells : Tiny.unitSize d^4 ≤ N :=
    (show Tiny.cells d ≤ 2^Tiny.cells d from Nat.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : Tiny.cells d ≤ Tiny.cells d*2)).trans masks)
  have one := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (d.1+1))).trans key
  rw [sq,pow_mul] at key
  exact ⟨GMP.Audit.Arithmetic.prefixes (Tiny.pos d) rows,
    GMP.Audit.Arithmetic.prefixes (Nat.succ_pos _) cells,
    GMP.Audit.Arithmetic.prefixes (by decide) masks,
    GMP.Audit.Arithmetic.prefixes (by decide) ch,
    GMP.Audit.Arithmetic.prefixes (by decide) one,
    GMP.Audit.Arithmetic.prefixes (Micro.two_pos _) key⟩


private theorem of_bits {n : ℕ} {d : Tiny.Shape}
    (big : 8 ≤ Time.width n) (bits : 24*Tiny.radix d^4 ≤ Time.width n/2) :
    Bound (Time.width n) (Scale.chip n) d := by
  let s := Scale.chip n
  let N := 2^(Time.width n/2)
  have hi : 2^(24*Tiny.radix d^4) ≤ N := Nat.pow_le_pow_right (by decide) bits
  have cap := (Tiny.capacity_le d).trans hi
  have ch : 2^(s+s) ≤ N := Nat.pow_le_pow_right (by decide) (by unfold s Scale.chip; omega)
  have rank := (guide d).trans hi
  have key : 2^((d.1+1)^2) ≤ N := by
    rw [Scale.guide] at rank
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos d.1)).trans rank
  obtain ⟨_,_,t⟩ := Tiny.generate_spec
  obtain ⟨_,_,q⟩ := Short.tables_spec
  have a := (q s d.1).1
  have all : Near.Audit.Complete N d :=
    ⟨cap,fun _ h => Near.Audit.exhaustive h,fun _ h => ⟨h.encode.1.trans_le cap,h.encode.2⟩⟩
  refine ⟨bits,(t d).1.read.size.le.trans cap,a.chips.table.size.le.trans ?_,
      a.rank.table.size.le.trans rank,ranges cap ch key,all,Near.Audit.array_bound all⟩
  rw [Micro.span,Micro.base,← pow_add]
  exact ch

set_option exponentiation.threshold 10000 in
private theorem packed {n B : ℕ} {d : Tiny.Shape} (f : Bool)
    (hn : 0 < n) (lo : 2 ≤ B) (cut : B^10000 ≤ Time.width n)
    (rows : d.1 ≤ Partition.smallFactor f 4*Scale.period n B) (cuts : d.2 ≤ 96*B) :
    Bound (Time.width n) (Scale.chip n) d := by
  have big : 2^470 ≤ Time.width n :=
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 470 ≤ 10000 by decide)).trans
      (Nat.pow_le_pow_left lo _)).trans cut
  have hp := Scale.radix_bound (d := d) hn (by omega) cut rows cuts
  exact of_bits ((by decide : 8 ≤ (2:ℕ)^470).trans big)
    (half big (hp.trans (Nat.mul_le_mul_right _ (constant_le f))))

open GMP.Panels GMP.Panels.FrozenChart
open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names

variable {n m k cap c extra : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {U : Plugs.Store} {f : Bool}
  {u : Near.Contact.Base} {cs : Cluster.Store} {P : Tour.Points} {x : Near.Engine.Batch 4}

/-- The exact plan computed for either installed orientation has
the size certificate, including every populated transition address. -/
theorem installed (b : Tiered.Built f h u cs P U cap c extra x) (small : x.tiny = true)
    {E : Type} (e : E) :
    let z := Near.Engine.shortPlan 4 f (Near.Engine.header (x.input e))
    Bound (Time.width n) z.1.1 z.1.2 := by
  have cuts : (x.shape f).2 ≤ 96*x.b := by
    change x.cuts ≤ _
    rw [b.cuts,b.b_eq]
    omega
  have rows : (x.shape f).1 ≤ Partition.smallFactor f 4*Scale.period x.n x.b := by
    change Partition.smallFactor f 4*x.s.1.2.2.2 ≤ _
    rw [b.fits.scale.stride]
    exact le_rfl
  have cut : x.b^10000 ≤ Time.width x.n := of_decide_eq_true small
  have low : 2 ≤ x.b := by rw [b.b_eq]; omega
  have z := packed (d := x.shape f) f b.fits.positive low cut rows cuts
  dsimp only
  rw [(Near.Engine.shortPlan_spec f x e b.fits.positive).1,← b.n_eq]
  exact z

/-- The same concrete bound holds for the contents of both auxiliary
tables. Only an upper radix can require the endpoint itself. -/
theorem Bound.catalog {w s : ℕ} {d : Tiny.Shape} (b : Bound w s d) :
    Near.Audit.ChipsBound (2^(w/2)) (Short.tables (s,d.1)).1 := by
  obtain ⟨_,_,ht⟩ := Short.tables_spec
  have c := (ht s d.1).1.chips.table
  have p := (ht s d.1).1.rank.table
  constructor
  · intro i hi
    rw [c.size] at hi
    rw [c.read Micro.start _ hi]
    let x := i/Micro.base s
    let y := i%Micro.base s
    have le := (Micro.radix_le s x).trans (b.words.chunks s (Nat.le_add_right _ _)).1
    exact ⟨(Micro.short_lt s x y).trans_le le,(Micro.pack_radix s x y).le.trans le,
      (Micro.peak_lt s x y).trans_le (b.words.chunks s (Nat.le_add_right _ _)).1⟩
  intro i hi
  rw [p.size] at hi
  rw [p.read 0 _ hi]
  let z := (Micro.Guide.header d.1,i)
  have h : Micro.Guide.test z ≤ Micro.Guide.count z := by
    unfold Micro.Guide.test Micro.tally
    apply Micro.sweep_spec (fun j (v : ℕ) => v ≤ j) le_rfl
    intro j _ v hv
    split
    · exact le_rfl
    exact hv.trans (Nat.le_succ _)
  have lt : Micro.Guide.count z < d.1+1 := Nat.mod_lt _ (Nat.succ_pos _)
  exact (h.trans_lt lt).trans_le (Nat.lt_two_pow_self.le.trans (b.words.query _ le_rfl).1)

end GMP.LocalWidth
