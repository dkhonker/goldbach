import FastFiniteLadder
import PairedFiniteBridge
namespace R32S0Four.Dense
private def seeds0 : List ℕ := [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3]
private theorem seed0 {i : ℕ} (h:i<96) : Two (4+2*i) :=
  rowCheck_sound seeds0 4 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds1 : List ℕ := [3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3]
private theorem seed1 {i : ℕ} (h:i<96) : Two (196+2*i) :=
  rowCheck_sound seeds1 196 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds2 : List ℕ := [5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7]
private theorem seed2 {i : ℕ} (h:i<96) : Two (388+2*i) :=
  rowCheck_sound seeds2 388 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds3 : List ℕ := [3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13]
private theorem seed3 {i : ℕ} (h:i<96) : Two (580+2*i) :=
  rowCheck_sound seeds3 580 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds4 : List ℕ := [3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43]
private theorem seed4 {i : ℕ} (h:i<96) : Two (772+2*i) :=
  rowCheck_sound seeds4 772 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds5 : List ℕ := [11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 3]
private theorem seed5 {i : ℕ} (h:i<96) : Two (964+2*i) :=
  rowCheck_sound seeds5 964 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds6 : List ℕ := [3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19]
private theorem seed6 {i : ℕ} (h:i<96) : Two (1156+2*i) :=
  rowCheck_sound seeds6 1156 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds7 : List ℕ := [29, 23, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5, 7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7, 41, 11, 3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 3, 5, 7, 43, 3, 5, 7]
private theorem seed7 {i : ℕ} (h:i<96) : Two (1348+2*i) :=
  rowCheck_sound seeds7 1348 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds8 : List ℕ := [17, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 31, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7]
private theorem seed8 {i : ℕ} (h:i<96) : Two (1540+2*i) :=
  rowCheck_sound seeds8 1540 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds9 : List ℕ := [11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 7, 47, 11, 13, 41, 17, 19, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 67, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43]
private theorem seed9 {i : ℕ} (h:i<96) : Two (1732+2*i) :=
  rowCheck_sound seeds9 1732 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds10 : List ℕ := [11, 13, 61, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 37, 3, 5, 7, 23, 11, 3, 5, 7, 3, 5, 7, 61, 11, 13, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 3]
private theorem seed10 {i : ℕ} (h:i<96) : Two (1924+2*i) :=
  rowCheck_sound seeds10 1924 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds11 : List ℕ := [3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7, 47, 11, 13, 41, 17, 19, 47, 23, 43, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13]
private theorem seed11 {i : ℕ} (h:i<96) : Two (2116+2*i) :=
  rowCheck_sound seeds11 2116 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds12 : List ℕ := [11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 31, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31]
private theorem seed12 {i : ℕ} (h:i<96) : Two (2308+2*i) :=
  rowCheck_sound seeds12 2308 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds13 : List ℕ := [23, 29, 31, 3, 5, 7, 53, 11, 13, 41, 17, 19, 3, 5, 7, 53, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 61, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 103, 11, 13, 31, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3]
private theorem seed13 {i : ℕ} (h:i<96) : Two (2500+2*i) :=
  rowCheck_sound seeds13 2500 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds14 : List ℕ := [3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 31, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3]
private theorem seed14 {i : ℕ} (h:i<96) : Two (2692+2*i) :=
  rowCheck_sound seeds14 2692 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds15 : List ℕ := [5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 37, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7]
private theorem seed15 {i : ℕ} (h:i<96) : Two (2884+2*i) :=
  rowCheck_sound seeds15 2884 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds16 : List ℕ := [53, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 37, 17, 19, 31, 3, 5, 7, 29, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 37, 11, 13, 31, 17, 19, 37, 23, 41, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 3, 3, 5, 7]
private theorem seed16 {i : ℕ} (h:i<96) : Two (3076+2*i) :=
  rowCheck_sound seeds16 3076 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds17 : List ℕ := [11, 11, 13, 3, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 3, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 37, 17, 19, 43, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 67]
private theorem seed17 {i : ℕ} (h:i<96) : Two (3268+2*i) :=
  rowCheck_sound seeds17 3268 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds18 : List ℕ := [3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7, 59, 11, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 37, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7]
private theorem seed18 {i : ℕ} (h:i<96) : Two (3460+2*i) :=
  rowCheck_sound seeds18 3460 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds19 : List ℕ := [29, 11, 13, 41, 17, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 79, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19]
private theorem seed19 {i : ℕ} (h:i<96) : Two (3652+2*i) :=
  rowCheck_sound seeds19 3652 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds20 : List ℕ := [11, 13, 79, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 37, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7]
private theorem seed20 {i : ℕ} (h:i<96) : Two (3844+2*i) :=
  rowCheck_sound seeds20 3844 i (slow_from_fast_rows (by decide +kernel)) h
private def seeds21 : List ℕ := [17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 3]
private theorem seed21 {i : ℕ} (h:i<31) : Two (4036+2*i) :=
  rowCheck_sound seeds21 4036 i (slow_from_fast_rows (by decide +kernel)) h
theorem paired_base_4096 : BinaryOrPrevious 4096 := by
  intro n hn h4 ht
  left
  obtain ⟨u,hu⟩:=hn
  by_cases h0 : n≤194
  · have h:=seed0 (i:=(n-4)/2) (by omega)
    simpa only [show 4+2*((n-4)/2)=n by omega] using h
  by_cases h1 : n≤386
  · have h:=seed1 (i:=(n-196)/2) (by omega)
    simpa only [show 196+2*((n-196)/2)=n by omega] using h
  by_cases h2 : n≤578
  · have h:=seed2 (i:=(n-388)/2) (by omega)
    simpa only [show 388+2*((n-388)/2)=n by omega] using h
  by_cases h3 : n≤770
  · have h:=seed3 (i:=(n-580)/2) (by omega)
    simpa only [show 580+2*((n-580)/2)=n by omega] using h
  by_cases h4 : n≤962
  · have h:=seed4 (i:=(n-772)/2) (by omega)
    simpa only [show 772+2*((n-772)/2)=n by omega] using h
  by_cases h5 : n≤1154
  · have h:=seed5 (i:=(n-964)/2) (by omega)
    simpa only [show 964+2*((n-964)/2)=n by omega] using h
  by_cases h6 : n≤1346
  · have h:=seed6 (i:=(n-1156)/2) (by omega)
    simpa only [show 1156+2*((n-1156)/2)=n by omega] using h
  by_cases h7 : n≤1538
  · have h:=seed7 (i:=(n-1348)/2) (by omega)
    simpa only [show 1348+2*((n-1348)/2)=n by omega] using h
  by_cases h8 : n≤1730
  · have h:=seed8 (i:=(n-1540)/2) (by omega)
    simpa only [show 1540+2*((n-1540)/2)=n by omega] using h
  by_cases h9 : n≤1922
  · have h:=seed9 (i:=(n-1732)/2) (by omega)
    simpa only [show 1732+2*((n-1732)/2)=n by omega] using h
  by_cases h10 : n≤2114
  · have h:=seed10 (i:=(n-1924)/2) (by omega)
    simpa only [show 1924+2*((n-1924)/2)=n by omega] using h
  by_cases h11 : n≤2306
  · have h:=seed11 (i:=(n-2116)/2) (by omega)
    simpa only [show 2116+2*((n-2116)/2)=n by omega] using h
  by_cases h12 : n≤2498
  · have h:=seed12 (i:=(n-2308)/2) (by omega)
    simpa only [show 2308+2*((n-2308)/2)=n by omega] using h
  by_cases h13 : n≤2690
  · have h:=seed13 (i:=(n-2500)/2) (by omega)
    simpa only [show 2500+2*((n-2500)/2)=n by omega] using h
  by_cases h14 : n≤2882
  · have h:=seed14 (i:=(n-2692)/2) (by omega)
    simpa only [show 2692+2*((n-2692)/2)=n by omega] using h
  by_cases h15 : n≤3074
  · have h:=seed15 (i:=(n-2884)/2) (by omega)
    simpa only [show 2884+2*((n-2884)/2)=n by omega] using h
  by_cases h16 : n≤3266
  · have h:=seed16 (i:=(n-3076)/2) (by omega)
    simpa only [show 3076+2*((n-3076)/2)=n by omega] using h
  by_cases h17 : n≤3458
  · have h:=seed17 (i:=(n-3268)/2) (by omega)
    simpa only [show 3268+2*((n-3268)/2)=n by omega] using h
  by_cases h18 : n≤3650
  · have h:=seed18 (i:=(n-3460)/2) (by omega)
    simpa only [show 3460+2*((n-3460)/2)=n by omega] using h
  by_cases h19 : n≤3842
  · have h:=seed19 (i:=(n-3652)/2) (by omega)
    simpa only [show 3652+2*((n-3652)/2)=n by omega] using h
  by_cases h20 : n≤4034
  · have h:=seed20 (i:=(n-3844)/2) (by omega)
    simpa only [show 3844+2*((n-3844)/2)=n by omega] using h
  have h:=seed21 (i:=(n-4036)/2) (by omega)
  simpa only [show 4036+2*((n-4036)/2)=n by omega] using h
#print axioms paired_base_4096
end R32S0Four.Dense
