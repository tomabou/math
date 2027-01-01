import GeneralMatching.Marks.Optimal

/-! 印の輸送を作り、解いてから各頂点の残った印数をリストにする。 -/
namespace GM.Marks
open WM WM.Machine WM.Machine.Code
noncomputable section

abbrev Values := List (ℕ × ℝ)
abbrev Query := (ℕ × ℕ) × Directed.Result × List Offer

def read (i : Query) : Values :=
  i.2.2.map fun x => (x.1,Directed.read i.1.1 i.1.2 i.2.1 (keep x))

def select (t : Near.Plan) (i : Task) : Values :=
  let w := size i.2.1
  let y := Directed.solve t (i.1,w,charges (payments i.2.2.1 i.2.2.2),arcs i.2.2.2)
  read ((i.1,w),y,i.2.2.2.2.2.1)

namespace P
def a : Code ℝ srcA := ((nat 4).binary arg .mulI).binary (nat 1) .plusI
def d : Code ℝ dstD := ((nat 4).binary arg .mulI).binary (nat 2) .plusI
def v : Code ℝ srcV := ((nat 4).binary arg .mulI).binary (nat 3) .plusI
def size : Code ℝ Marks.size := ((nat 8).binary arg .mulI).binary (nat 1) .plusI
def zero {Γ : Type} : Code ℝ (fun _ : Γ => ((0,0):Directed.Weight)) :=
  (atom .zero).pair (atom .zero)
def send : Code ℝ Marks.send :=
  ((nat 4).binary arg.fst .mulI).pair
    ((arg.snd.fst.seq a).pair ((arg.snd.snd.seq d).pair zero))
def fill : Code ℝ Marks.fill :=
  a.pair ((atom .zeroI).pair (d.pair zero))
def keep : Code ℝ Marks.keep :=
  (arg.fst.seq d).pair ((arg.fst.seq v).pair ((arg.snd.fst.seq d).pair zero))
def lose : Code ℝ Marks.lose :=
  (arg.fst.seq v).pair ((arg.fst.seq v).pair
    ((atom .zeroI).pair ((atom .one).pair (atom .zero))))
def arcs : Code ℝ Marks.arcs :=
  (arg.snd.snd.snd.map (arg.snd.seq send)).append
    ((arg.snd.fst.map (arg.snd.seq fill)).append
      ((arg.snd.snd.fst.map (arg.snd.seq keep)).append
        (arg.snd.snd.fst.map (arg.snd.seq lose))))
def payments : Code ℝ (fun i : ℝ × Raw => Marks.payments i.1 i.2) :=
  (arg.snd.fst.map ((arg.snd.seq a).pair ((atom .zeroI).pair arg.fst.fst))).append
    ((arg.snd.snd.fst.map ((atom .zeroI).pair ((arg.snd.seq d).pair arg.fst.fst))).append
      (arg.snd.snd.snd.fst.map
        ((arg.snd.fst.seq v).pair ((atom .zeroI).pair arg.snd.snd.snd))))
def read : Code ℝ Marks.read :=
  arg.snd.snd.map (arg.snd.fst.pair
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.seq keep))).seq Directed.P.read))
def select (t : Near.Plan) : Code ℝ (Marks.select t) :=
  let raw := arg.snd.snd.snd
  let w := arg.snd.fst.seq size
  let p := (arg.snd.snd.seq payments).seq GM.P.charges
  let y := (arg.fst.pair (w.pair (p.pair (raw.seq arcs)))).seq (Directed.P.solve t)
  ((arg.fst.pair w).pair (y.pair raw.snd.snd.fst)).seq read

theorem keep_time (i : Offer) : keep.time i ≤ 160 := by
  unfold keep d v zero
  scalar_time; simp only [nat_time]; omega

theorem arcs_time (r : Raw) :
    arcs.time r ≤ 300*r.2.2.2.length + 300*r.2.1.length + 600*r.2.2.1.length + 100 := by
  unfold arcs
  apply le_trans (append_le _ _ _)
  have l := map_le (W:=ℝ) (Γ:=Raw) arg.snd.snd.snd (arg.snd.seq send) r 175
    (fun i _ => by unfold send a d zero; scalar_time; simp only [nat_time]; omega)
  have k := map_le (W:=ℝ) (Γ:=Raw) arg.snd.fst (arg.snd.seq fill) r 175
    (fun i _ => by unfold fill a d zero; scalar_time; simp only [nat_time]; omega)
  have h := map_le (W:=ℝ) (Γ:=Raw) arg.snd.snd.fst (arg.snd.seq keep) r 175
    (fun i _ => by have := keep_time i; scalar_time; omega)
  have j := map_le (W:=ℝ) (Γ:=Raw) arg.snd.snd.fst (arg.snd.seq lose) r 175
    (fun i _ => by unfold lose v; scalar_time; simp only [nat_time]; omega)
  have p := append_le (W:=ℝ) (Γ:=Raw) (arg.snd.snd.fst.map (arg.snd.seq keep))
    (arg.snd.snd.fst.map (arg.snd.seq lose)) r
  have t := append_le (W:=ℝ) (Γ:=Raw) (arg.snd.fst.map (arg.snd.seq fill))
    ((arg.snd.snd.fst.map (arg.snd.seq keep)).append (arg.snd.snd.fst.map (arg.snd.seq lose))) r
  simp only [List.length_map,arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at *
  omega


theorem payments_time (L : ℝ) (r : Raw) :
    payments.time (L,r) ≤ 200*(r.1.length + r.2.1.length + r.2.2.1.length) + 100 := by
  unfold payments
  let f : Code ℝ (fun z : ℝ × Raw => z.2.1.map (fun i => (srcA i,0,z.1) : ℕ → Pay)) :=
    arg.snd.fst.map ((arg.snd.seq a).pair ((atom .zeroI).pair arg.fst.fst))
  let g : Code ℝ (fun z : ℝ × Raw => z.2.2.1.map (fun i => (0,dstD i,z.1) : ℕ → Pay)) :=
    arg.snd.snd.fst.map ((atom .zeroI).pair ((arg.snd.seq d).pair arg.fst.fst))
  let j : Code ℝ (fun z : ℝ × Raw =>
      z.2.2.2.1.map (fun i => (srcV i.1,0,i.2.2) : Offer → Pay)) :=
    arg.snd.snd.snd.fst.map ((arg.snd.fst.seq v).pair ((atom .zeroI).pair arg.snd.snd.snd))
  have hf : f.time (L,r) ≤ 135*r.1.length+20 := by
    unfold f
    apply le_trans (map_le _ _ _ 90 ?_)
    · scalar_time; omega
    · intro i _; unfold a; scalar_time; simp only [nat_time]; omega
  have hg : g.time (L,r) ≤ 135*r.2.1.length+20 := by
    unfold g
    apply le_trans (map_le _ _ _ 90 ?_)
    · scalar_time; omega
    · intro i _; unfold d; scalar_time; simp only [nat_time]; omega
  have hj : j.time (L,r) ≤ 135*r.2.2.1.length+20 := by
    unfold j
    apply le_trans (map_le _ _ _ 90 ?_)
    · scalar_time; omega
    · intro i _; unfold v; scalar_time; simp only [nat_time]; omega
  apply le_trans (append_le f (g.append j) (L,r))
  have := append_le g j (L,r)
  simp only [List.length_map] at this ⊢
  omega

theorem read_time (n w : ℕ) (y : Directed.Result) (l : List Offer) :
    read.time ((n,w),y,l) ≤ (302*n+600)*l.length+30 := by
  unfold read
  apply le_trans (map_le _ _ _ (302*n+540) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _
    have := keep_time i
    have := Directed.P.read_time n w y (Marks.keep i)
    scalar_time; omega

end P

def cost (t : Near.Plan) (n : ℕ) := Directed.fee t n + (302*n+6000)*2^n+600

theorem cost_bound (t : Near.Plan) : Growth.Bound t.D t.degree (cost t) := by
  have small := (((Growth.Bound.log t.D).times 302).plus 6000).mul (Chain.pow_bound t.Dpos)
  exact (((Directed.fee_bound t).add small).plus 600).cast (by unfold Near.Plan.degree; omega)

theorem select_spec {m : Market} {r : Raw} {q L n : ℕ} {u : ℕ → ℕ} {p : Near.Plan}
    (h : Data m q L u r) (good : Near.Good p n) (big : 4*size q ≤ 2^n) :
    (∃ t, Retained m L u t ∧
      Catalog m.V (fun i => (i,(t i:ℝ))) (select p (n,q,L,r))) ∧
    (P.select p).time (n,q,L,r) ≤ cost p n := by
  obtain ⟨⟨x,opt,read⟩,spent⟩ := Directed.solve_spec good big h.ready
  refine ⟨⟨_,h.retained opt,?_⟩,?_⟩
  · apply h.marks.map_eq
    intro i hi
    have he := read _ (h.mem_arcs.mpr (.inr (.inr (.inl ⟨i,hi,rfl⟩))))
    exact Prod.ext rfl (he.trans (by simp [saved,hi]))
  · have a := h.left.bound h.ha
    have b := h.right.bound h.hd
    have c := h.marks.bound h.hv
    have e := h.pairs.bound h.he
    have small : q ≤ 2^n := by unfold size at big; omega
    have := P.arcs_time r
    have := P.payments_time L r
    have := (GM.P.charges_time (payments L r)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.pay_size) _)
    have ht := (P.read_time n (size q)
      (Directed.solve p (n,size q,charges (payments L r),arcs r)) r.2.2.1).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (c.trans small)) _)
    have hw : P.size.time q ≤ 55 := by unfold P.size; scalar_time; simp only [nat_time]; omega
    unfold P.select cost
    scalar_time
    simp only [Nat.add_mul] at ht ⊢
    omega

end
end GM.Marks
