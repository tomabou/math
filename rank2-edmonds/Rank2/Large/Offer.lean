import Rank2.Large.Order
import Rank2.Large.Residual

/-! One dynamic extension, with an optional restriction on allowed
pivot rows. All row choices are made by a scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Residual
open Matrix Run Code Cache Finset Submodule
variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [DecidableEq E]
  {s b N t H : ℕ} {g : Gauge K} {A : Matrix E I K} {J M : Finset E}
  {V : Submodule K (E → K)} {P : Matrix E E K} {x : E → K}
  {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}

def push (m : MM.Product E I (Fin s)) (c : ℕ) (j : E) :
    Code (Packet E I s) (Tape E I s) :=
  .seq (.pair .fst (factors j)) (Cache.append m c)

def eligible (j : E) : Code (Packet E I s) Flag :=
  Tests.neg (.isZero (.atIdx .snd j))

def offer (m : MM.Product E I (Fin s)) (J M : Finset E) :
    Flow (Packet E I s) (Tape E I s) (Option E) :=
  (Flow.seekAll eligible (Online.ordered M)).bind fun
    | none => .exec .fst none
    | some j => .exec (push m J.card j) (some j)

def gain (J : Finset E) : Option E → Finset E
  | none => J
  | some j => insert j J

def action (P : Matrix E E K) (x : E → K) : Option E → Matrix E E K
  | none => P
  | some j => revise P x j

omit [Fintype E] [Online.Address E] in
theorem gain_mono (J : Finset E) (r : Option E) : J ⊆ gain J r := by
  cases r with
  | none => exact fun _ h => h
  | some j => exact subset_insert _ _

omit [Online.Address E] [Online.Address I] in
theorem push_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (hx : ∀ i, height g (x i) ≤ b) {j : E} (hj : (P *ᵥ x) j ≠ 0) :
    ∃ T', Holds g N b A (revise P x j) (insert j J) (V ⊔ K ∙ x) T' ∧
      Meets ((push m J.card j).run (height g) (T.tape,P *ᵥ x)) T'.tape
        (N*(readCost s+12)+10 + bill s N t J.card (insert j J).card) (peak N H b) := by
  have hn : j ∉ J := fun he => hj (hf.chart.clear x j he)
  have hc := hf.chart.step hj
  have hg := hf.span.add hx
  have hr := height_vec hl hf hx
  have hs : scalarH N b ≤ storeH N b := by unfold storeH; omega
  have hy : Small g (scalarH N b) T.total := by
    rw [hf.table]; exact table_small hl hf.chart hf.span
  have hu := table_small hl hc hg
  rw [layout,← hf.table] at hu
  obtain ⟨T',he,hb,hm⟩ := append_meets hl.valid hf.good
    (hl.pos.trans_le hl.chunk) (by unfold storeH; omega) hl.rows hl.cols hl.pos hl.chunk
    (into_small hr j) (v := T.total.row j) (fun i => (hy j i).trans hs) (hu.mono hs)
  have ha := factors_meets hl hf hr j
  have ht : Meets ((Code.fst : Code (Packet E I s) _).run (height g) (T.tape,P *ᵥ x))
      T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨T',⟨hc,hg,?_,?_⟩,?_⟩
  · rw [layout,← hf.table,he]
  · rw [card_insert_of_notMem hn]; exact hb
  · rw [card_insert_of_notMem hn]
    exact (seq_meets (pair_meets ht ha) hm).weaken (by omega) (by unfold peak; omega)

omit [Fintype I] [DecidableEq E] [Online.Address E] [Online.Address I] in
theorem eligible_spec (g : Gauge K) (T : Cache.Data E I K s) (v : E → K)
    (j : E) :
    Tests ((eligible j) : Code (Packet E I s) Flag) (height g) (T.tape,v)
      (v j ≠ 0) 5 0 := by
  have hv : Meets ((Code.snd : Code (Packet E I s) _).run (height g) (T.tape,v))
      v 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (Tests.zero (atIdx_meets j hv)).not

omit [Online.Address I] in
theorem offer_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (hx : ∀ i, height g (x i) ≤ b) (hs : Seen M (V ⊔ K ∙ x)) :
    ∃ r T', Holds g N b A (action P x r) (gain J r) (V ⊔ K ∙ x) T' ∧
      (r = none ↔ x ∈ V) ∧ (∀ j, r = some j → j ∈ M ∧ j ∉ J) ∧
      Flow.Holds (offer m J M) (height g) (T.tape,P *ᵥ x) T'.tape r
        (cost N s + bill s N t J.card (gain J r).card) (peak N H b) := by
  obtain ⟨r,hr,hw⟩ := Flow.seekAll_spec (eligible_spec g T (P *ᵥ x)) (Online.ordered M)
  simp only [Online.mem_ordered,Online.length_ordered] at hr hw
  have hM := card_le_univ M
  unfold offer
  have hc := hl.rows
  have hN : 0 < N := hl.pos.trans_le hl.chunk
  cases r with
  | none =>
    have hm : P *ᵥ x ∈ V ⊔ K ∙ x := by
      have hu : x ∈ V ⊔ K ∙ x := mem_sup_right (mem_span_singleton_self x)
      have hv : x-P *ᵥ x ∈ V ⊔ K ∙ x := mem_sup_left (hf.chart.carry x)
      simpa using Submodule.sub_mem _ hu hv
    have hz := hs _ hm (fun j hj => by by_contra hn; exact hr j ⟨hj,hn⟩)
    have ht : Meets ((Code.fst : Code (Packet E I s) _).run (height g) (T.tape,P *ᵥ x))
        T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨none,T,⟨hf.chart.unchanged hz,hf.span.add hx,hf.table,hf.good⟩,
      iff_of_true rfl ((hf.chart.iff_zero x).mp hz),by simp,?_⟩
    refine Flow.Holds.weaken (Flow.Holds.bind hw (Flow.exec_spec ht _)) ?_ (Nat.zero_le _)
    unfold cost; rw [Nat.mul_add N]; omega
  | some j =>
    obtain ⟨hj,hn⟩ : j ∈ M ∧ (P *ᵥ x) j ≠ 0 := hr
    have hJ : j ∉ J := fun he => hn (hf.chart.clear x j he)
    have hv : x ∉ V := fun he => hn (congrFun (hf.chart.kills x he) j)
    obtain ⟨T',ht,hm⟩ := push_spec hl hf hx hn
    refine ⟨some j,T',ht,by simp [hv],by simp [hj,hJ],?_⟩
    refine Flow.Holds.weaken (Flow.Holds.bind hw (Flow.exec_spec hm _)) ?_ (by omega)
    simp only [cost,gain,Nat.mul_add]
    omega

end Rank2.Large.Residual
