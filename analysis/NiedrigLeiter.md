# Die Vergleichsfunktion bei seltenen Erfolgen

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Hilfsbeweis.** Wir verwenden [Leiter](Leiter.md), [Linear](Linear.md) §§5,6 mit der analytischen Lösung aus [Konvergenz](Konvergenz.md) und die Skalierungsidee aus [HochLinear](HochLinear.md). Die neue Frage betrifft den verschwindenden Anstieg der stationären Lösung bei null. Der Austausch am einzelnen Gitterpunkt geht auf Donald A. Berry zurück, der homogene Vergleich auf Rishi Popawala.

## 1. Stationäre Lösung

Sei $0<p\le\kappa$ klein, $P=\sqrt{1-p}$, $\xi$ Bernoulli mit Parameter $p$ und $\zeta=(\xi-p)/P$. Der Schritt ist zentriert mit Varianz $p$, positiv von Größe $P$ und negativ von Größe $p/P$. Für die zugehörigen Leiterhöhen aus Leiter §2 gelten

$$
   0\le H_-\le Cp,\qquad 0<H_+\le1,\qquad
   cp\le\ell_-=\mathbb E H_-\le Cp,\qquad c\le\ell_+=\mathbb E H_+\le1.
$$

Die untere Schranke für $\ell_-$ folgt schon aus dem ersten Misserfolg, die für $\ell_+$ aus der Wiener-Hopf-Identität am Quadrat $2\ell_-\ell_+=p$. Für jedes feste $p$ gelten die Identitäten aus Leiter und Linear nach Multiplikation der dortigen Höhen mit $\sqrt p$. Wir leiten die hier gebrauchte Gleichmäßigkeit explizit ab.

Für $1/2\le\alpha,\beta\le2$ sei $Q=Q_{\alpha,\beta}$ wie in Leiter (10), für $z\ge0$ also

$$
              Q(z)=\frac{\ell_-}{\ell_+}
                  \sum_{j\ge0}\mathbb E\min(\beta H_+,(z-\alpha L_j)_+)
$$

mit den Summen $L_j$ unabhängiger absteigender Höhen und einem davon unabhängigen $H_+$. Die negative Seite ist das Negative der vertauschten positiven. Die stationäre Gleichung lautet

$$
               Q(z)=\mathbb E[Q(z+\alpha\zeta)]^+
                              +\mathbb E[Q(z-\beta\zeta)]^- .         \tag{1}
$$

Dabei ist $[v]^+=\max(v,0)$ und $[v]^-=\min(v,0)$. Setze $C_p=Q_{1,1}$. Die folgenden Steigungsschranken gelten für die einseitigen Ableitungen und damit für endliche Differenzen durch Integration,

$$
          c\min(1,p+|z|)\le Q'(z)\le C\min(1,p+|z|).                 \tag{2}
$$

In der Tat ist die erwartete Anzahl der $L_j$ in einem Intervall der Länge $d$ höchstens $C(1+d/p)$, da schon der erste Schritt mit fester Wahrscheinlichkeit eine Abnahme mindestens $cp$ liefert. Die Ableitungsformel aus HochLeiter §2 liefert damit die obere Schranke, denn die Länge des beteiligten Intervalls für $L_j$ ist höchstens $C\min(z,1)$ bei $z\ge0$. Für die untere Schranke gilt $\Pr(\beta H_+>c_0)\ge c$ mit kleinem festem $c_0$. Die Abstände der $\alpha L_j$ sind höchstens $Cp$. In $(z-c_0,z]$ liegen deshalb bei hinreichend kleinem $\kappa$ mindestens $c(1+\min(z,1)/p)$ dieser Punkte. Für die linke Ableitung nimmt man entsprechend die halb offene Variante und betrachtet bei null die gespiegelte Formel. Die Lipschitzkonstante von $Q$ in den Parametern an Stelle $z$ ist höchstens $C(1+|z|)$ durch dieselbe Intervallrechnung wie in HochLeiter §2.

Mit $m_+=\beta/\alpha,\ m_-=\alpha/\beta$, $\epsilon=\operatorname{sgn}z$ sei $K(z)=Q(z)-m_\epsilon z$. Verwende die symmetrische Verschiebung $\xi_0=\alpha(B_1-B_2)+\beta(B_3-B_4)$ aus Linear §5.1 mit den vier unabhängigen Dichten $\Pr(H_->r)/\ell_-$ auf $r\ge0$. Es gilt $|\xi_0|\le Cp$ und außerhalb eines festen Intervalls exakt

$$
                   \mathbb E_{\xi_0} K(z+\xi_0)=d_\epsilon,          \tag{3}
$$

mit den Formeln aus Linear (20). Die Konstanten sind gleichmäßig beschränkt und Lipschitz in den Parametern durch die Schranken für die Leiterhöhen. Somit ist auch $K$ selbst beschränkt. Es gilt $d_0=d_+(1,1)=-\mathbb E\zeta^3/(3p)=-(1-2p)/(3P)$ aus der Wiener-Hopf-Identität an der dritten Potenz und $d_\pm=\pm d_0+O(|\alpha-1|+|\beta-1|)$.

## 2. Zustände und Testfunktion

In den Einheiten von [NiedrigWege](NiedrigWege.md) sei $S,T$ die jeweilige aktuelle Masse beider Arme, $p_A,p_B$ ihre Mittel, $h$ die Zahl der Beobachtungen nach der jeweiligen ersten Wahl, also $G_0=p_A-p_B$. Hier sind $L,p,P$ fest, $A_*=pL$, $U=L(p_A-p)/P,\ V=L(p_B-p)/P,\ R=U-V$. Nehme an, dass

$$
 x=S/L=1+O(u),\qquad y=T/L=1+O(u),\qquad H=1+ph\le C u A_*,
 \qquad p_A,p_B\in[p/3,3p].
$$

Die Konstanten sind vorab fest. Mit den Funktionen $B,P_\pm$ von Konvergenz setze

$$
 \begin{aligned}
    w&=H/A_*,\qquad r=\sqrt{\frac{p_A(1-p_A)}{p(1-p)}},\qquad
                      Z=R+r\sqrt H B(x,y,w),\\
    \alpha&=L/(S+1),\quad\beta=L/(T+1),\quad
               C_*=(y/x)(1+P_+'(0)),\\
    J&=H_0+ph,\quad b_J=(1+d_0\sqrt{2/\pi}/\sqrt J)^{-1},
                          \qquad \Lambda=C_* b_J,\\
    E_J(z)&=2\int_{|z|/\sqrt J}^\infty e^{-v^2/2}\,dv/\sqrt{2\pi}.
 \end{aligned}
$$

$H_0$ ist hinreichend groß und fest. Die Verschiebung $c=r\sqrt H B$ erfüllt NiedrigWege (1) mit $\partial_i=\partial_S-\partial_h,\ \partial_j=\partial_T-\partial_h$ bei fester Höhe $U$. In der Tat liefern die Ableitungen der Wurzel die entsprechenden Potenzen von $p/H$, und jede Parameterableitung an $B$ trägt $1/L=p/A_*\le Cu p/H$ bei. Die Ableitung von $r$ in $U$ ist $O(1/A_*)$, die zweite $O(1/A_*^2)$. Somit gilt an einem einzelnen Schritt

$$
  |\Delta c|\le Cu\left(\frac p{\sqrt H}
                        +\frac{\sqrt H}{A_*}\mathbf1_{\rm Erfolg}\right).
                                                                         \tag{4}
$$

Die Faktoren $\alpha,\beta,C_*,d_\pm$ ändern sich um höchstens $C/L$, $b_J$ um höchstens $C p J^{-3/2}$. Die Verschiebungen $\xi_0$ der Eltern und Kinder lassen sich mit Abstand höchstens $Cp/L$ koppeln.

Für $|d|\le Cp$ schreibe $z=Z+d,\ \epsilon=\operatorname{sgn}z$ und definiere

$$
 \begin{aligned}
 F_d&=R+d+r\sqrt H P_\epsilon(z/(r\sqrt H)),\\
 A_d&=F_d+\Lambda\{K(z)+d_\epsilon(E_J(z)-1)\},\\
 \bar A&=\mathbb E_{\xi_0}A_{\xi_0},\\
 A^+&=\mathbb E_{\xi_0}[A_{\xi_0}\mathbf1_{\{Z+\xi_0>0\}}],\qquad
 A^-=\mathbb E_{\xi_0}[A_{\xi_0}\mathbf1_{\{Z+\xi_0<0\}}].
 \end{aligned}                                                       \tag{5}
$$

Bei $z=0$ setze $A_d=0$ nach Stetigkeit. Wir teilen hier nach dem **Argument**. Damit gilt stets $A^++A^-=\bar A$. Das Vorzeichen von $A_d$ bei sehr kleinen $z$ wird für diese Aufteilung nicht gebraucht.

### 2.1 Genauigkeit im Zentrum

Auf jedem festen beschränkten $z$-Intervall ist

$$
 A_d=\Lambda Q(z)+E(z),\qquad E(0)=0,\qquad
              |\partial_z E(z)|\le C\left(
                    \frac1L+\frac u{\sqrt H}+J^{-3/2}\right).        \tag{6}
$$

Andere Parameter werden bei dieser Ableitung festgehalten. Tatsächlich ist $F_d=z+r\sqrt H(P_\epsilon(z/(r\sqrt H))-B)$ und daher

$$
 E(z)=F_d-\Lambda m_\epsilon z+
                        \Lambda d_\epsilon(E_J(z)-1).
$$

Die einseitige Ableitung von $F_d$ an null ist $1+P_\epsilon'(0)=C_*m_\epsilon+O(1/L)$ durch die Flussbedingung in Konvergenz. Die zweite Ableitung ist $O(u/\sqrt H)$. Die Ableitung von $E_J(z)-1$ ist $-\epsilon\sqrt{2/\pi}/\sqrt J+O(z^2 J^{-3/2})$. Wegen $1-b_J=b_Jd_0\sqrt{2/\pi}/\sqrt J$, $m_\epsilon=1+O(u)$ und $\epsilon d_\epsilon=d_0+O(u)$ folgt (6). Die Schranke gilt mit einer von weiterer Vergrößerung von $H_0$ unabhängigen Konstanten.

Bei festem $z$ kostet die Änderung von $E(z)$ an einem Misserfolg höchstens

$$
                      C p(1/A_*+u/\sqrt H+J^{-3/2}).                 \tag{7}
$$

Im Ausdruck für $E$ kommen bei festem Argument keine Parameterableitungen an $Q$ vor. Bei $F_d$ kostet die Änderung von $x,y,w$ in diesem Ausdruck höchstens $C/L$, da man die Parameterableitungen des Unterschieds $P_\epsilon(v)-B$ mit $C|v|$ abschätzen darf. Der logarithmische Zuwachs von $r\sqrt H$ ist $O(p/A_*+p/H)$ und sein Beitrag höchstens $Cu$ mal dieser Betrag für beschränktes $z$. Die übrigen Änderungen kosten $C/L+Cp J^{-3/2}$. Dies ergibt (7).

Für spätere feste kleine $\rho$ mit $p\le\rho$ wählen wir $H_0$ groß genug und dann $u$ klein genug, so dass (6) höchstens $\rho$ ist. Damit gilt für jedes feste $D>0$ bei $|Z|\le D\rho$

$$
             |A_d|\le C_D\rho^2,\qquad
                  |\partial_z A_d|\le C_D\rho .                      \tag{8}
$$

Für $D$ hinreichend groß, $|Z|\ge D\rho$ und alle Verschiebungen ist das Vorzeichen von $A_d$ das von $Z$. Dies folgt aus (2), (6) im festen Bereich und außerhalb durch $F_d=z+O(u|z|)$ und die beschränkte Klammer in (5). Die Konstante in (8) ist unabhängig von der Wahl kleinerer $\rho,p,u$ und größerer $H_0$.

Definiere $\Delta=[\bar A]^+-A^+$. Nach dem Vorzeichenvergleich verschwindet sie außerhalb des Bereichs $|Z|\le D\rho$ und ist sonst $O(\rho^2)$. Bei den beiden Misserfolgskindern desselben Punktes gilt

$$
             |\Delta(A^-,B)-\Delta(A,B^-)|\le C p\rho               \tag{9}
$$

mit den Zeichen an den Armen im Sinn eines Misserfolgs. Denn die Argumente unterscheiden sich um $O(p)$ durch (4), und (8) liefert denselben Lipschitzfaktor auch für die nach dem Argument getrennten Teile bei festem Parametersatz, da sie in null stetig verschwinden. Der Parameterwechsel bei festem Argument kostet höchstens $C/L+CpJ^{-3/2}$ zuzüglich (7) durch die Lipschitzschranke für $Q$ im Zentrum. Das genügt wegen $1/A_*\le Cu$ und der Wahl von $H_0,u$. Für die gekoppelten Verschiebungen gilt dieselbe Rechnung. Insbesondere kostet der Übergang zu den echten Vorzeichenteilen von $\bar A$ in **einer** Anwendung des Austauschs höchstens $Cp\rho$, weil die beiden Misserfolgsbeiträge entgegengesetzte Vorzeichen haben und die Erfolgsgewichte $O(p)$ sind.

## 3. Fehler eines Schrittes

Ein Strich bezeichne das jeweilige Kind und $P_A,P_B$ die wirklichen Erwartungswerte nach einer Beobachtung auf dem betreffenden Arm. Für $h\ge1$ gilt mit genügend großem festem $D_3$

$$
\begin{split}
 |P_A(A^+)'+P_B(A^-)'-\bar A|
 \le C_{H_0}p\bigg(&\frac1{A_*}
       +\left(\frac uH+\frac{|U|}{A_* H}+H^{-3/2}\right)e^{-c Z^2/H}\\
       &+\left(\frac u{\sqrt H}+\frac{|U|}{A_*}\right)
                                     \mathbf1_{\{|Z|\le D_3\}}\bigg).
\end{split}                                                          \tag{10}
$$

Die Konstante $c>0$ im Exponenten darf ebenfalls von $H_0$ abhängen. Am Blatt gilt

$$
                   |\bar A-R|\le C_{H_0}(u+e^{-cZ^2}).              \tag{11}
$$

Tatsächlich folgt (11) genau wie in Linear (25) aus (3), der Zentrierung der Verschiebung und $|P_\epsilon(v)|\le Cu$ bei $H=1$.

### 3.1 Zentrum

Für $|Z|\le D_3$ vergleiche bei fester Verschiebung $d$ und gekoppelten Verschiebungen der Kinder mit (1), multipliziert mit $\Lambda$. Die homogenen Höhenschritte sind $\alpha\zeta$ bzw. $\beta\zeta$. Die wahren Höhenänderungen sind $\alpha(\xi-p_A)/P$ bzw. $\beta(\xi-p_B)/P$ mit der jeweiligen Erfolgswahrscheinlichkeit. Die Unterschiede in möglichen Argumenten und Wahrscheinlichkeiten kosten $C(|U|+|V|)/L$ zuzüglich der Änderung von $c$. Letztere kostet nach (4) im Mittel höchstens $Cup/\sqrt H$. Die Änderungen von $\alpha,\beta,\Lambda$ sowie der gekoppelten Verschiebungen kosten $C/L+CpJ^{-3/2}$. Alle diese Rechnungen benutzen die festen Lipschitzkonstanten von $Q$ samt den nach dem Vorzeichen getrennten Teilen im Zentrum. Wegen $|V|\le|U|+D_3+Cu\sqrt H$ sind sämtliche Kosten in (10) enthalten.

Beim verbleibenden Fehler $E$ aus (6) müssen wir den Faktor $p$ gewinnen. Die beiden Erfolgsbeiträge haben dieses Gewicht schon. Am Misserfolg sind die jeweiligen Argumente höchstens $Cp$ vom Elternargument entfernt. Für $|z|>Cp$ mit genügend großem festen Faktor liegt also genau eines der beiden Misserfolgskinder in seinem zu benutzenden Vorzeichenbereich. Sein Beitrag unterscheidet sich nach (6), (7) um höchstens $Cp(1/A_*+u/\sqrt H+J^{-3/2})$ vom entsprechenden Elternterm, einschließlich des fehlenden Erfolgsgewichts. Bei kleinerem $|z|$ haben bereits alle einzelnen Misserfolgs- und Elternbeiträge diese Schranke wegen $E(0)=0$. Das liefert (10) im Zentrum.

### 3.2 Außerhalb des Zentrums

Alle Kinder und benötigten Verschiebungen liegen auf derselben Halbseite und außerhalb des Bereichs, der für (3) ausgeschlossen ist. Für das zugehörige Vorzeichen $\epsilon$ wird nur der gewählte Arm $e$ gemittelt. Die gemittelte Funktion (5) lautet an diesen Stellen

$$
            \bar A=\mathbb E_{\xi_0}F_{\xi_0}
                    +\Lambda d_\epsilon\mathbb E_{\xi_0} E_J(Z+\xi_0).
$$

Für festes $d$ ist der Fehler von $F_d$ höchstens

$$
            C p\left(\frac1{A_*}+\frac uH e^{-cZ^2/H}\right).        \tag{12}
$$

Hierbei reicht die Rechnung Linear §6.2 in den folgenden Einheiten. Mit $x_e=S_e/L$ und zunächst auch am Kind festem $r$ lautet die glatte Gleichung aus Konvergenz

$$
      \mathcal D F_d+\tfrac12 r^2 x_e^{-2}\partial_R^2 F_d=0,\qquad
                   \mathcal D=-\partial_H+A_*^{-1}\partial_{x_e}.
$$

Hier schließt $\partial_H$ die Abhängigkeit über $w=H/A_*$ ein. Bei unabhängigen Variablen $H,w$ wäre der Operator entsprechend $-\partial_H+A_*^{-1}(\partial_{x_e}-\partial_w)$. Der Schritt in den Parametern hat Länge $p$ in Richtung $\mathcal D$. Der Höhenzuwachs ist zentriert mit zweitem Moment $p[L/(S_e+1)]^2 p_e(1-p_e)/(p(1-p))$ und drittem absolutem Moment höchstens $Cp$. Der Unterschied des zweiten Moments von $p r^2 x_e^{-2}$ ist daher höchstens $Cp(1/L+|R|/A_*)$. Nach Multiplikation mit $|\partial_R^2 F_d|\le Cu e^{-cZ^2/H}/\sqrt H$ genügt $Cp/A_*$, da $|R|\le|Z|+Cu\sqrt H$. Für die Reste verwende die drei Ableitungsschranken aus Linear §6.2 mit $A_*$ für den Nenner der Parameteränderung anstelle von $L$. Die Terme aus dritter Höhenordnung, gemischter zweiter Höhen- und erster Parameterordnung sowie zweiter Parameterordnung tragen die Faktoren $O(p)$, $O(p^2)$ und $O(p^2)$. Sie liegen damit in (12).

Am ersten Arm ändert sich außerdem $r$. Wegen des Martingalmittels und der Ableitungsschranken aus §2 sind die bedingten ersten vorzeichenbehafteten und zweiten Momente seiner Änderung im Betrag höchstens $Cp/A_*^2$. Der Kreuzterm mit der Höhenänderung ist im absoluten Mittel höchstens $Cp/A_*$. Die ersten beiden Ableitungen von $F_d$ in $r$ sind höchstens $Cu\sqrt H$, die gemischte mit der Höhe höchstens $Cu$. Entwickle deshalb an festen Kindparametern erst in $r$ und nimm den linearen Koeffizienten bei der alten Höhe. Die Kosten sind höchstens $Cp/A_*$. Damit ist (12) gezeigt.

Bei der ergänzenden Wärmefunktion genügt $\varepsilon=(1+|U|+|V|)/A_*$. Die wirkliche Änderung des Arguments $Z$ ist beschränkt, hat drittes absolutes Moment höchstens $Cp$ und erstes vorzeichenbehaftetes Moment im Betrag höchstens $Cup/\sqrt H$ nach (4). Das zweite Moment ist $p(1+O(u+\varepsilon))$, durch dieselbe Rechnung wie für (12) mit dem Zusatz aus (4). Mit $\partial_J E_J=\tfrac12\partial_z^2 E_J$ ergibt die Entwicklung in der Höhe und im Zeitparameter $J$ den Fehler

$$
              C_{H_0}p((u+\varepsilon)/H+H^{-3/2})e^{-c Z^2/H}.
$$

Für $\varepsilon$ genügt wie in HochLinear §5.4 die Schranke $C(1+|U|+|Z|+u\sqrt H)/A_*$. Der Anteil aus $|Z|$ geht nach Multiplikation mit der Gaußfunktion in $C/A_*$ ein. Die Änderungen von $\Lambda,d_\epsilon$ und der Verschiebung kosten höchstens $C_{H_0}p/A_*+C_{H_0}pH^{-3/2}e^{-cZ^2/H}$. Der Wechsel der Verschiebung bei (12) kostet ebenfalls höchstens $Cp/A_*$. Das vervollständigt (10).

## 4. Fester Vergleichsbereich

Bei $|Z|\le D$ für beliebig festes $D$ folgt aus (2), (5), (6) und der Lipschitzschranke in den Parametern

$$
                  |\bar A-C_p(Z)|\le C_D(p+u+H^{-1/2}).             \tag{13}
$$

Hierfür genügt $|\xi_0|\le Cp$ und $\Lambda=1+O(u+H^{-1/2})$. Die Konstante von (13) kann unabhängig von einer Vergrößerung von $H_0$ gewählt werden. Insbesondere gibt (2) bei $1/2\le |Z|\le 2$ eine absolute positive untere Steigungsschranke für die hier anzunähernde Funktion $C_p$. $\square$
