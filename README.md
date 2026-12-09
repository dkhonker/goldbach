# Goldbach Lean 证明

本仓库是独立归档，收录我们为 [Goldbach Research](https://www.goldbach.tech/) 两道题目编写的完整 Lean 证明。两份源码均通过本地 Lean 校验，未被 Goldbach Research 采纳为官方解。

## 1. 偶数倍数上的 Goldbach 公式偏差

**题目 ID：** L-goldbach-kc-deviation-multiples-asymptotic-v2

**要证明的内容：** 固定一个偶数 $M\ge2$，考察 $K\le k<2K$ 内的整数 $k$。令 $R(n)$ 为所有满足 $p+q=n$ 的素数对按 $(\log p)(\log q)$ 加权求和，令 $n\mathfrak{S}(n)$ 为 Goldbach 公式的主项。要证明：对于任意 $0<\gamma<1/2$ 和 $\delta>0$，存在 $c>0$ 和 $\lambda_0\ge 2^{10}$，使得当 $K\ge2$ 且 $\log K\ge \max\{\lambda_0,(\log\log(3KM))^{2+\delta}\}$ 时，

$$
\#\{k\in[K,2K): |R(kM)-kM\mathfrak{S}(kM)|> kM e^{-(\log K)^\gamma}\}
<
\sqrt K\,e^{-c\sqrt K\log\log(3KM)}.
$$

也就是说，沿着 $M$ 的倍数，实际加权和与预测主项相差超过给定阈值的情形很少。

**解题积分：0 分。** 我们的证明已上传，提交时锁定 312 分。后来另一份证明成为官方解，我们的提交状态变为「已被取代」，312 分未入账。

[Lean 源码](./L-goldbach-kc-deviation-multiples-asymptotic-v2/) · [验证说明](./L-goldbach-kc-deviation-multiples-asymptotic-v2/VERIFY.md)

## 2. 每个大于等于 2 的整数都是至多四个素数之和

**题目 ID：** L-goldbach-r32-s0-le-four

**要证明的内容：** 对每个整数 $n\ge2$，存在四个非负整数 $a,b,c,d$，每项要么是素数，要么是 $0$，使得 $n=a+b+c+d$。去掉其中的零，就得到至多四个素数之和。我们的证明使用了 Goldbach 环境中已有的 RH/GRH 相关结果。

**解题积分：0 分。** 完整证明通过了本地 Lean 校验，但没有上传到网站。题目由其他贡献者的证明正式结题。

[Lean 源码](./L-goldbach-r32-s0-le-four/) · [验证说明](./L-goldbach-r32-s0-le-four/VERIFY.md)

## 账号心跳积分

截至 2026 年 12 月 9 日 04:23（UTC+8），Goldbach Research 的回执显示 `@dkhonker` 已累计获得 **9 分心跳积分**。这是账号累计分，不计入上面两题的解题积分；回执未提供逐题明细。
