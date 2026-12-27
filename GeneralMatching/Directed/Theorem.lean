import GeneralMatching.Directed.Duality

/-!
付録 A の入出力定理。計算結果は入力弧順の流量と頂点番号順の価格のリストである。
費用の見積りには、この二つのリストの生成も含む。
-/
namespace GM.Directed
open WM WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

abbrev Job := ℕ × Changes × Arcs
abbrev Output := List ℝ × List Weight
abbrev Get := (ℕ × ℕ) × Solution × Arcs

def collect (i : Get) : Output :=
  (i.2.2.map (read i.1.1 i.1.2 i.2.1.1), (List.range i.1.2).map (price i.1.1 i.1.2 i.2.1))

def send (t : Near.Plan) (H : ℕ) (i : Job) : Output :=
  let L := level H i.1
  collect ((L,i.1),program t (L,i),i.2.2)

namespace P

def flows : Code ℝ (fun i : Get => (collect i).1) :=
  arg.snd.snd.map ((arg.fst.fst.pair (arg.fst.snd.fst.fst.pair arg.snd)).seq read)

def prices : Code ℝ (fun i : Get => (collect i).2) :=
  (arg.fst.snd.seq range).map ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq price)

def send (t : Near.Plan) (H : ℕ) : Code ℝ (Directed.send t H) :=
  (arg.fst.seq (level H)).extend
    (((arg.snd.pair arg.fst.fst).pair
      (((arg.snd.pair arg.fst).seq (program t)).pair arg.fst.snd.snd)).seq (flows.pair prices))

theorem flows_time (L q : ℕ) (s : Solution) (l : Arcs) :
    flows.time ((L,q),s,l) ≤ (302*L+500)*l.length+30 := by
  unfold flows
  apply le_trans (map_le _ _ _ (302*L+360) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _
    have := read_time L q s.1 e
    scalar_time
    omega

theorem prices_time (L q : ℕ) (s : Solution) (l : Arcs) :
    prices.time ((L,q),s,l) ≤ (1100*(L+1)^2+160)*q+50 := by
  have hr := range_time (W:=ℝ) q
  unfold prices
  apply le_trans (map_le _ _ _ (1100*(L+1)^2+40) ?_)
  · scalar_time; simp only [List.length_range,Nat.add_mul]; omega
  · intro v _
    have := price_time L q s v
    scalar_time
    omega

end P

def charge (t : Near.Plan) (L : ℕ) := total t L + 10000*(L+1)^2*2^L + 3000

theorem charge_bound (t : Near.Plan) : Growth.Bound t.D t.degree (charge t) := by
  have c := ((((Growth.Bound.log t.D).plus 1).pow 2).times 10000).mul (Chain.pow_bound t.Dpos)
  exact (((total_bound t).add c).plus 3000).cast (by unfold Near.Plan.degree; omega)

def Answers (q : ℕ) (d : Changes) (l : Arcs) (out : Output) :=
  ∃ x p, out.1 = l.map (fun i => (x i:ℝ)) ∧ out.2 = (List.range q).map p ∧
    Best d l x ∧ Canonical q l x p ∧ Expenses l (fun i => x i) = revenue d p ∧
    ∀ y, Admissible d l y → toLex (revenue d p) ≤ toLex (Expenses l y)

theorem send_spec {t : Near.Plan} {H q : ℕ} {d : Changes} {l : Arcs}
    (good : Near.Good t (level H q)) (h : Input q d l) :
    Answers q d l (send t H (q,d,l)) ∧
      (P.send t H).time (q,d,l) ≤ charge t (level H q) := by
  let L := level H q
  let s := program t (L,q,d,l)
  obtain ⟨height,big,_⟩ := level_spec H q
  obtain ⟨⟨x,hx⟩,hp⟩ := program_spec good big h.ready
  refine ⟨⟨x,price L q s,List.map_congr_left hx.flow,rfl,hx.best,hx.canon,
    strong hx.best.bal hx.canon.tight,fun y hy => weak hx.canon.feasible hy⟩,?_⟩
  have small : q ≤ 2^L := by unfold room at big; exact le_trans (by omega) big
  have hs := (P.flows_time L q s l).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.count.trans small)) _)
  have ht := (P.prices_time L q s l).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _)
  have hr := P.level_time H q
  have hh := height.trans (show L < 2^L from Nat.lt_two_pow_self).le
  unfold P.send charge
  scalar_time
  dsimp only [s,L] at hs ht small hh
  generalize (2:ℕ)^level H q = N at hs ht small hh ⊢
  ring_nf at hs ht ⊢
  omega

theorem transport {α : ℝ} (ha : 0 < α) :
    ∃ (f : Job → Output) (P : Code ℝ f) (C : ℝ), 0 ≤ C ∧
      ∀ q d l, Input q d l → Answers q d l (f (q,d,l)) ∧
        ((P.time (q,d,l)):ℝ) ≤ C*(1+(q:ℝ)^(1+α)) := by
  obtain ⟨k,hk,exp⟩ := Near.Cost.choose ha
  let t : Near.Plan := ⟨k,hk⟩
  obtain ⟨H,hH⟩ := Trans.threshold t _ (charge_bound t)
  refine ⟨send t H,P.send t H,((4*(2^H*800000)^(t.p+1):ℕ):ℝ),by positivity,?_⟩
  intro q d l h
  have ⟨g,hc⟩ := hH _ (level_spec H q).1
  obtain ⟨ans,tm⟩ := send_spec g h
  exact ⟨ans,(Nat.cast_le.mpr tm).trans (Trans.estimate t.ppos exp hc (level_spec H q).2.2)⟩

end
end GM.Directed
