// Ambient DOM, browser global, and minimal Node build declarations for strict TypeScript.

interface StudyMathApi {
  typeset(element: HTMLElement, tex: string, displayMode?: boolean): void;
  render(element: Element, source: string, withLinks?: boolean): string[];
}

interface AnnotationCommandItem {
  title: string;
  href?: string;
  open?: () => void;
}

interface ReaderAnnotationsApi {
  mount(tools: HTMLElement, lane: HTMLElement | null): void;
  note(block: HTMLElement): void;
  commands(query: string): AnnotationCommandItem[];
}

interface TurnstileRenderOptions {
  sitekey: string;
  action?: string;
  language?: string;
  size?: 'normal' | 'compact' | 'flexible';
  theme?: 'light' | 'dark' | 'auto';
  callback?: (token: string) => void;
  'expired-callback'?: () => void;
  'error-callback'?: () => void;
}

interface TurnstileApi {
  render(container: HTMLElement | string, options: TurnstileRenderOptions): string;
  reset(widgetId?: string): void;
  remove(widgetId: string): void;
}

interface KatexApi {
  render(
    tex: string,
    element: HTMLElement,
    options?: {
      displayMode?: boolean;
      throwOnError?: boolean;
      trust?: boolean;
      maxSize?: number;
    },
  ): void;
}

interface Window {
  studyMath?: StudyMathApi;
  readerAnnotations?: ReaderAnnotationsApi;
  turnstile?: TurnstileApi;
  katex: KatexApi;
}

declare var studyMath: StudyMathApi;

interface CSSStyleDeclaration {
  zoom: string;
}

declare const Buffer: {
  from(input: string, encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): Uint8Array<ArrayBuffer> & {
    toString(encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): string;
    equals(other: Uint8Array): boolean;
  };
  from(input: ArrayBuffer | ArrayLike<number>): Uint8Array<ArrayBuffer> & {
    toString(encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): string;
    equals(other: Uint8Array): boolean;
  };
};

declare const process: {
  argv: string[];
  env: Record<string, string | undefined>;
  cwd(): string;
  exit(code?: number): never;
  stderr: { write(chunk: string): boolean };
  stdout: { write(chunk: string): boolean };
};

declare module 'node:child_process' {
  export interface ExecFileSyncOptions {
    cwd?: string;
    input?: string | Uint8Array;
    encoding?: 'utf-8' | 'utf8';
    stdio?: 'pipe' | 'inherit' | Array<'pipe' | 'inherit' | 'ignore'>;
    env?: Record<string, string | undefined>;
  }
  export function execFileSync(file: string, args?: readonly string[], options?: ExecFileSyncOptions & { encoding: 'utf-8' | 'utf8' }): string;
  export function execFileSync(file: string, args?: readonly string[], options?: ExecFileSyncOptions): Uint8Array;
}

declare module 'node:fs' {
  export function existsSync(path: string): boolean;
  export function mkdirSync(path: string, options?: { recursive?: boolean }): string | undefined;
  export function readFileSync(path: string, encoding: 'utf-8' | 'utf8'): string;
  export function readFileSync(path: string): Uint8Array & { equals(other: Uint8Array): boolean };
  export function writeFileSync(path: string, data: string | Uint8Array, encoding?: 'utf-8' | 'utf8'): void;
}

declare module 'node:path' {
  export function dirname(p: string): string;
  export function join(...paths: string[]): string;
  export function resolve(...paths: string[]): string;
  export function relative(from: string, to: string): string;
  const path: {
    dirname: typeof dirname;
    join: typeof join;
    resolve: typeof resolve;
    relative: typeof relative;
  };
  export default path;
}

declare module 'node:url' {
  export function fileURLToPath(url: string | URL): string;
}
