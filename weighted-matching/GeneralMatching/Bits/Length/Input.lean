import GeneralMatching.Fresh.Program
import Near.Binary

/-!
# 有理入力の長さ

辺番号、端点、既約分数の分子の絶対値と分母を二進表記し、符号を
各辺一ビットと数える。頂点数は一度だけ記録する。初期の共通分母の
証明には同じ辺リストを二部版の入力としても眺める。
-/
namespace GM.Bits
open WM.Machine
open WM.Bits (Grade Window Fits Data ok)
noncomputable section

structure RationalGraph where
  n : ℕ
  edges : WM.Edges ℚ
  numbered : (edges.map WM.number).Nodup
  bounds : ∀ e ∈ edges, WM.src e < n ∧ WM.dst e < n

def RationalGraph.split (H : RationalGraph) : WM.Instance ℚ :=
  ⟨H.n,H.n,H.edges,H.numbered,H.bounds⟩

def embed (H : RationalGraph) : GM.Graph :=
  let x := WM.Bits.embed H.split
  ⟨H.n,x.edges,x.numbered,x.bounds⟩

def inputBits (H : RationalGraph) :=
  WM.Bits.digits H.n + H.edges.length + (H.edges.map WM.Bits.recordBits).sum

def bitLength (q : ℚ) :=
  1 + WM.Bits.digits q.num.natAbs + WM.Bits.digits q.den

theorem input_pos (H : RationalGraph) : 0 < inputBits H := by
  unfold inputBits WM.Bits.digits
  omega

theorem edge_count (H : RationalGraph) : (embed H).m ≤ inputBits H := by
  change (H.edges.map WM.Bits.embedEdge).length ≤ _
  rw [List.length_map]
  unfold inputBits
  omega

def initial (H : RationalGraph) := WM.Bits.initial H.split

theorem initial_time (H : RationalGraph) : (initial H).t ≤ 2 * inputBits H := by
  change WM.Bits.inputBits H.split ≤ _
  simp only [WM.Bits.inputBits,RationalGraph.split,WM.Instance.m,inputBits]
  omega

theorem input_ok (H : RationalGraph) : ok (initial H) Grade.bot (embed H).input := by
  have h := WM.Bits.input_ok H.split
  exact ⟨h.1.1,h.2⟩

/-- 全セルが有限の同じ桁数に収まる作業領域を測定に使う。 -/
def blankSide : Double.Scratch :=
  let e : GM.Edge := (0,0,0,0)
  (fun _ => none,fun _ => e,fun _ => e,fun _ => e)

def blank : Fresh.Scratch := (blankSide,blankSide)

theorem scratch_ok (w : Window) : ok w Grade.bot blankSide := by
  have z : ok w Grade.bot (0 : ℕ) := (WM.Bits.fits_nat 0).mpr (Nat.zero_le _)
  have h : ok w Grade.bot ((0,0,0,0) : GM.Edge) := ⟨z,z,z,Fits.zero w 0⟩
  exact ⟨fun _ => trivial,fun _ => h,fun _ => h,fun _ => h⟩

theorem state_ok (w : Window) (a b : Fresh.Stream) :
    ok w Grade.bot (Fresh.state blank a b) :=
  ⟨⟨scratch_ok w,trivial,fun _ => trivial⟩,scratch_ok w,trivial,fun _ => trivial⟩

end
end GM.Bits
